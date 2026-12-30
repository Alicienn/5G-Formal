import FiveG.Pfcp.PfdManagement

/-! What the notes under the tables of the PFCP node related messages demand (29.244 7.4). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-! ## Elements that need others, or a feature -/

/-- The content of a PFD Contents IE in a PFD Management Request. `multipleAnnounced`: the UP function announced the PFDE feature.
From: 29.244 7.4.3.1 -/
structure PfdContentsSent where
  contents : Octets
  multipleAnnounced : Bool
deriving DecidableEq
/-- A flag for a property with multiple values is 1: additional Flow Descriptions, additional URLs, additional Domain Names and their protocols. -/
def PfdContentsSent.multiple (x : PfdContentsSent) : Bool := bitOf x.contents 1 6 || bitOf x.contents 1 7 || bitOf x.contents 1 8
def pfdContentsSent (s : PfcpStep) : List PfdContentsSent := match s.happens with
  | .passes m _ => if !m.message.is .pfdManagementRequest then [] else match s.before.upAnnounces m.source m.target .multipleValuePfds with
    | none => []
    | some b => (((m.message.all.contents 58).flatMap fun o => ((elementsOf o).contents 59)).flatMap fun o => (elementsOf o).contents 61).map (⟨·, b⟩)
  | _ => []

/-- The CP function provisions a PFD Contents that has a property with multiple values only if the UP function supports the PFDE feature. -/
abbrev multipleValuesNeedTheFeature : Rule PfdContentsSent where
  sources := [⟨"29.244", "7.4.3.1"⟩, ⟨"29.244", "5.2.1A.4"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.multiple = true
  demands x := x.multipleAnnounced = true
  respected := ⟨[0x20], true⟩
  broken := ⟨[0x20], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multipleValuesNeedTheFeature.watch : Watch multipleValuesNeedTheFeature where read := observe pfdContentsSent

/-- A GTP-U Path QoS Control Information, an N6 Delay Measurement Report or a Clock Drift Report that a node sends: its IE type and the types of the elements in it. `severalNwTts`: the UPF supports more than one NW-TT. `available`: for a clock drift report, the IE types of the Network Instance, DNN and S-NSSAI that are known to be available; `unavailable`: those known not to be.
From: 29.244 7.4.4.1.3, 29.244 7.4.5.1.4, 29.244 7.4.5.1.8 -/
structure GroupSent where
  type : Nat
  elements : List Nat
  severalNwTts : Bool := false
  available : List Nat := []
  unavailable : List Nat := []
deriving DecidableEq
def groupsSent (s : PfcpStep) : List GroupSent := match s.happens with
  | .passes m _ =>
    let n := s.before.node m.source
    let told (b : Bool) : List Nat := [(Fact.networkInstanceAvailable, 22), (.dnnAvailable, 159), (.snssaiAvailable, 257)].filterMap fun (f, t) => if n.knows f == some b then some t else none
    m.message.all.filterMap fun (t, o) =>
      if [205, 238, 356].contains t && !o.isEmpty then some ⟨t, typesIn (elementsOf o), n.knows .severalNwTts == some true, told true, told false⟩ else none
  | _ => []

/--  -/
abbrev pathControlNamesItsPaths : Rule GroupSent where
  sources := [⟨"29.244", "7.4.4.1.3"⟩, ⟨"29.244", "5.24.5.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.type = 238
  demands x := 103 ∈ x.elements ∨ 241 ∈ x.elements
  respected := ⟨238, [103, 237], false, [], []⟩
  broken := ⟨238, [237], false, [], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathControlNamesItsPaths.watch : Watch pathControlNamesItsPaths where read := observe groupsSent

/-- An N6 Delay Measurement Report has either the N6 Delay Measurement Information or the N6 Delay Measurement Failure Information. -/
abbrev measurementOrFailure : Rule GroupSent where
  sources := [⟨"29.244", "7.4.5.1.8"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.type = 356
  demands x := ¬ (357 ∈ x.elements ↔ 376 ∈ x.elements)
  respected := ⟨356, [358, 22, 375, 156, 357], false, [], []⟩
  broken := ⟨356, [358, 22, 375, 156], false, [], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementOrFailure.watch : Watch measurementOrFailure where read := observe groupsSent

/--  -/
abbrev reportTellsItsNwTt : Rule GroupSent where
  sources := [⟨"29.244", "7.4.5.1.4"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.type = 205 ∧ x.severalNwTts = true
  demands x := (22 ∈ x.elements ∨ 22 ∈ x.unavailable) ∧ ∀ t ∈ [159, 257], t ∈ x.available → t ∈ x.elements
  respected := ⟨205, [206, 209, 22, 159], true, [22, 159], [257]⟩
  broken := ⟨205, [206, 209, 22], true, [22, 159], [257]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportTellsItsNwTt.watch : Watch reportTellsItsNwTt where read := observe groupsSent

/-! ## What the receiver makes of a message -/

/-- What a node does with the Recovery Time Stamp of a message that it received.
From: 29.244 7.4.4.1.1, 29.244 7.4.4.2 -/
structure StartTimeReceived where
  message : MessageKind
  used : Bool
deriving DecidableEq
def startTimesReceived (s : PfcpStep) : List StartTimeReceived := match s.happens with
  | .acts n (.did .usesStartTime b) => match (s.before.node n).lastReceived with
    | some m => if (m.message.element 96).isSome then m.message.kind?.toList.map (⟨·, b⟩) else []
    | none => []
  | _ => []

/--  -/
abbrev startTimeOfASetupIsIgnored : Rule StartTimeReceived where
  sources := [⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.2"⟩, ⟨"23.527", "4.2"⟩, ⟨"23.527", "8.1A"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.message ∈ [.associationSetupRequest, .associationSetupResponse]
  demands x := x.used = false
  respected := ⟨.associationSetupRequest, false⟩
  broken := ⟨.associationSetupRequest, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startTimeOfASetupIsIgnored.watch : Watch startTimeOfASetupIsIgnored where read := observe startTimesReceived

/-- A UPF that did not send the Packet Inspection functionality IE to a CP function. `inspects`: whether the UPF has packet inspection capabilities; `learned`: how the CP function finds which.
From: 29.244 7.4.4.1.1 -/
structure InspectionUntold where
  inspects : Option Bool := none
  learned : Option InspectionLearning := none
deriving DecidableEq
/-- The message sets up or updates an association, and its sender has not sent the element 360 so far. -/
def inspectionUntold (s : PfcpNet) (m : Travelling) : Bool :=
  [MessageKind.associationSetupRequest, .associationSetupResponse, .associationUpdateRequest, .associationUpdateResponse].any m.message.is && (m.message.element 360).isNone && ((s.toldBy m.source m.target).controls.get? 360).isNone
def inspectionsUntold (s : PfcpStep) : List InspectionUntold := match s.happens with
  | .acts n (.inspects b) => match (s.before.node n).lastSent with
    | some m => if inspectionUntold s.before m then [{ inspects := some b }] else []
    | none => []
  | .acts n (.learnsInspection w) => match (s.before.node n).lastReceived with
    | some m => if inspectionUntold s.before m then [{ learned := some w }] else []
    | none => []
  | _ => []

/--  -/
abbrev silentUpfMayInspect : Rule InspectionUntold where
  sources := [⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.3"⟩, ⟨"29.244", "7.4.4.4"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := x.inspects.isSome = true
  demands x := x.inspects = some true
  respected := { inspects := some true }
  broken := { inspects := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silentUpfMayInspect.watch : Watch silentUpfMayInspect where read := observe inspectionsUntold

/--  -/
abbrev untoldInspectionIsConfiguredOrAssumed : Rule InspectionUntold where
  sources := [⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.3"⟩, ⟨"29.244", "7.4.4.4"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.learned.isSome = true
  demands x := x.learned = some .localConfiguration ∨ x.learned = some .allRequired
  respected := { learned := some .allRequired }
  broken := { learned := some .otherwise }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def untoldInspectionIsConfiguredOrAssumed.watch : Watch untoldInspectionIsConfiguredOrAssumed where read := observe inspectionsUntold

end FiveG.Pfcp
