import FiveG.X2ap.SgNBRelease

/-! The MeNB initiated SgNB Release as a course of events: who sends the request and what its elements stand for (36.423 9.1.4.11), what each node then does (36.423 8.7.9.2).

What no packet shows is read from notes, `Event.inside`. A note about one UE starts with its MeNB UE X2AP ID on two octets; what follows is given with each note. -/
namespace FiveG.X2ap
open Aper

/-- The mode of the RLC entity of an E-RAB.
From: 36.423 9.2.119, 36.423 9.3.5
Also: RLC Mode -/
inductive RlcMode where
  | am
  | umBidirectional
  | umUnidirectionalUl
  | umUnidirectionalDl
  | added
deriving DecidableEq

/-- What the rules look at in an SGNB RELEASE REQUEST ACKNOWLEDGE. `rlcModes`: the RLC Mode of each item of the E-RABs Admitted To Be Released List.
From: 36.423 9.1.4.12 -/
structure ReleaseAcknowledge where
  sgNBId : Option Number
  rlcModes : List (Number × RlcMode)
  hasScgUeHistory : Bool
deriving DecidableEq

/-- What a MeNB wants when it sends a message.
From: 36.423 9.1.4.11 -/
inductive ReleaseAim where
  | releaseOfResources
  | other
deriving DecidableEq

/-- What an en-gNB may release for a UE: the resources of the UE-associated signalling connection with the MeNB, or others.
From: 36.423 8.7.9.2 -/
inductive ReleasedResource where
  | signallingConnection
  | other
deriving DecidableEq

/-- A message that RRC nodes exchange inside a container: CG-ConfigInfo, or anything else.
From: 38.331 CG-ConfigInfo -/
inductive InterNodeMessage where
  | cgConfigInfo
  | other
deriving DecidableEq

/-- The release of one UE: the request on its way, what the two nodes knew and had set before, and what they do after it, until the UE is added again.
`allocated...`: the identifiers that each node has allocated on this interface.
`obtainedSgNBId`: the MeNB has got an SgNB UE X2AP ID for this UE from the en-gNB.
`configured`: how each E-RAB really is. `requestsForwarding`: the E-RABs for which the MeNB requests data forwarding.
`hostedWith`: the RLC mode that the en-gNB used for each E-RAB it hosted. `mnTerminated`: the E-RABs that the target MeNB reconfigured as MN-terminated bearers; no rule reads it, see `TransferredBearers`.
`cpcTriggered`: a Conditional PSCell Change has been triggered for the UE.
`supports...`: the en-gNB, or for the history the MeNB, supports what the text asks for "if supported".
`providesUserData`: the en-gNB still provides user data to the UE after the request.
`releases`: the resources whose release it initiates. `confirms`: it confirms the request. `acknowledge`: the acknowledgement it sends to the MeNB.
`forwards`: the E-RABs whose packets it forwards, and to where. `status`: the E-RABs whose PDCP SN and HFN status it includes in SN STATUS TRANSFER.
`countsTime`: from the completion, the MeNB counts the time since the release. `reportsTime`: it gives this time to the MME. `updatesHistory`: it updates the UE History Information with the PSCell history received.
From: 36.423 8.7.9.2, 36.423 9.1.4.11 -/
structure Release where
  sender : X2Node
  receiver : X2Node
  request : ReleaseRequest
  aim : ReleaseAim
  containerHolds : InterNodeMessage
  allocatedMeNBIds : List Number
  allocatedExtensions : List Number
  allocatedSgNBIds : List Number
  obtainedSgNBId : Bool
  configured : List (Number × ResourceConfiguration)
  requestsForwarding : List (Number × Direction)
  hostedWith : List (Number × RlcMode)
  mnTerminated : List Number
  cpcTriggered : Bool
  supportsContextKept : Bool
  supportsStatus : Bool
  supportsCpc : Bool
  supportsHistory : Bool
  providesUserData : Bool
  releases : List ReleasedResource
  confirms : Bool
  acknowledge : Option ReleaseAcknowledge
  forwards : List (Number × Direction × TunnelEndpoint)
  status : List (Number × Direction)
  considersCpcExecuted : Bool
  countsTime : Bool
  reportsTime : Bool
  updatesHistory : Bool
deriving DecidableEq

/-! ## From a capture -/

def rlcMode : Reader RlcMode := do
  match ← enumerated 4 2 with
  | some 0 => return .am
  | some 1 => return .umBidirectional
  | some 2 => return .umUnidirectionalUl
  | some _ => return .umUnidirectionalDl
  | none => return .added

/-- The start of an item of the E-RABs Admitted To Be Released List. What follows is not needed. -/
def acknowledgedItem : Reader (Number × RlcMode) := do
  let _ ← nat 2
  let e ← eRabId
  let m ← rlcMode
  let _ ← (fun s => some ((), ⟨[], s.read⟩) : Reader Unit)
  return (e, m)

def releaseAcknowledge (p : Pdu) : Option ReleaseAcknowledge :=
  if p.is 31 .successful then some ⟨content (p.get 207 sgNBId), ((content (p.get 318 (listed acknowledgedItem))).getD []).filterMap (·.value), (p.get 415 allBitsLeft).isSome⟩ else none
where allBitsLeft : Reader Unit := fun s => some ((), ⟨[], s.read⟩)

/-- The E-RAB ID that starts an item, after `skip` bits of its own preamble. What follows is not needed. -/
def itemStart {α : Type} (r : Reader α) : Reader α := do
  let _ ← nat 2
  let a ← r
  fun s => some (a, ⟨[], s.read⟩)

/-- The E-RABs of an SN STATUS TRANSFER. Each item must have a UL COUNT and a DL COUNT, which are a PDCP SN and an HFN. -/
def statusItems (p : Pdu) : List (Number × Direction) :=
  if p.is 4 .initiating then (((content (p.get 18 (listed (itemStart eRabId)))).getD []).filterMap (·.value)).flatMap fun e => [(e, .ul), (e, .dl)] else []

/-- The configuration of each E-RAB in an SGNB ADDITION REQUEST. A DRB ID, from 1 to 32 and more, stands between the two. -/
def addedConfigurations (p : Pdu) : List (Number × ResourceConfiguration) :=
  ((content (p.get 205 (listed (itemStart (do let e ← eRabId; let _ ← extensible (nat 5); return (e, ← resourceConfiguration)))))).getD []).filterMap (·.value)

/-- How a UE is known on this interface: the MeNB UE X2AP ID, with the extension if there is one.
From: 36.423 9.2.24, 36.423 9.2.86 -/
abbrev UeKey := Option Number × Option Number

def ueOf (p : Pdu) : UeKey := (content (p.get 111 meNBId), content (p.get 157 idExtension))

/-- The messages from one node to another about one UE. -/
def aboutUe (l : List Step) (node to : String) (ue : UeKey) : List Pdu := l.filterMap fun s => (s.message? node to).filter (ueOf · == ue)

/-- The notes of a node about one UE, without the two octets that name it. -/
def notesOn (l : List Step) (node what : String) (ue : UeKey) : List (List Nat) := (noted l node what).filterMap fun d =>
  if some (.inRange (Aper.toNat (ofOctets (d.take 2)))) == ue.1 then some ((d.drop 2).map (·.toNat)) else none

def noteERab : List Nat → Number := fun d => .inRange (d.getD 0 16)

/-- What a node is towards another: the one that asks for an SgNB addition is the MeNB, the other the en-gNB. -/
def roleOf (before : List Step) (node other : String) : Option X2Node := before.findSome? fun s =>
  if (s.message? node other).any (·.is 27 .initiating) then some .meNB else if (s.message? other node).any (·.is 27 .initiating) then some .enGNB else none

/-- What a rule needs to know of a release before it is judged. A capture that says nothing about it is not a proof that nothing happened.
From: none, a choice of what to look at in a capture -/
inductive ReleaseView where
  | sending
  | identifiers
  | aim
  | container
  | configuration
  | userPlane
  | forwarding
  | terminated
  | userData
  | resources
  | confirmation
  | hosting
  | status
  | cpc
  | meNBAfter
  | history
deriving DecidableEq

/-- Which event is judged: the request, or the first thing the en-gNB or the MeNB does after it.
From: none, a choice of what to look at in a capture -/
inductive Judged where
  | request
  | enGNB
  | meNB
deriving DecidableEq

/-- Every SGNB RELEASE REQUEST between two nodes that an SGNB ADDITION REQUEST has shown to be a MeNB and an en-gNB.
Identifiers are judged only when the EN-DC X2 Setup was seen: then every identifier given since is known.
User plane packets are recognised by the tunnel identifier; an S1 message of the MeNB with the Time Since Secondary Node Release after the completion counts as a report of the time. -/
def releases (view : ReleaseView) (judged : Judged) (es : List Event) : List (Nat × Release) := (around [] (steps ["x2ap", "s1ap"] es)).filterMap fun (before, s, rest) => do
  let p ← s.message? s.node s.to
  let m ← releaseRequest p
  let menb := s.node
  let gnb := s.to
  let from_ ← roleOf before menb gnb
  let to ← roleOf before gnb menb
  let ue := ueOf p
  let adds := fun (a : Step) => (a.message? menb gnb).any fun q => q.is 27 .initiating && ueOf q == ue
  let after := rest.takeWhile fun a => !(adds a)
  let since := before.takeWhile fun a => !(adds a)
  let note := fun l node what => notesOn l node what ue
  let all := before ++ after
  let supports := fun node what => !(noted all node what).isEmpty
  let sent := aboutUe after gnb menb ue
  let ack := (sent.filterMap releaseAcknowledge).head?
  let done := (after.dropWhile fun a => !((a.message? gnb menb).any fun q => q.is 31 .successful && ueOf q == ue)).drop 1
  let changed := (aboutUe since menb gnb ue ++ aboutUe since gnb menb ue).any fun q => q.code == 29 || q.code == 30
  let added := if changed then [] else ((before.filter adds).head?.bind (·.message? menb gnb)).map addedConfigurations |>.getD []
  let presence := fun n => if n == 1 then ResourcePresence.present else .notPresent
  let configured := ((note before menb "configures E-RAB").map fun d => (noteERab d, (⟨presence (d.getD 1 0), presence (d.getD 2 0), presence (d.getD 3 0)⟩ : ResourceConfiguration))) ++ added
  let wanted := ((note before menb "requests UL forwarding").map fun d => (noteERab d, Direction.ul)) ++ ((note before menb "requests DL forwarding").map fun d => (noteERab d, .dl))
  let endpoints := (m.endpoints .ul).map (fun (e, t) => (e, Direction.ul, t)) ++ (m.endpoints .dl).map fun (e, t) => (e, .dl, t)
  let tunnels := after.filterMap fun a => match a.what with
    | .gtpu d => if a.node == gnb && d.getD 1 0 == 255 then endpoints.find? fun (_, _, t) => t.teid == Aper.toNat (ofOctets ((d.drop 4).take 4)) else none
    | _ => none
  -- a note of forwarding: the E-RAB, the tunnel identifier on four octets, the address
  let place := fun (d : List Nat) => (⟨ofOctets ((d.drop 5).map (·.toUInt8)), false, ((d.drop 1).take 4).foldl (fun n o => n * 256 + o) 0⟩ : TunnelEndpoint)
  let forwarded := ((note after gnb "forwards UL packets").map fun d => (noteERab d, Direction.ul, place d)) ++ ((note after gnb "forwards DL packets").map fun d => (noteERab d, .dl, place d))
  let status := sentStatus after gnb menb ue
  let modes := [RlcMode.am, .umBidirectional, .umUnidirectionalUl, .umUnidirectionalDl]
  let hosted := (note before gnb "hosts E-RAB").filterMap fun d => (modes[d.getD 1 4]?).map (noteERab d, ·)
  let terminated := (all.map (·.node)).eraseDups.flatMap fun n => (note all n "reconfigures E-RAB as MN-terminated").map noteERab
  let released := (note after gnb "initiates the release of").flatten.map fun n => if n == 0 then ReleasedResource.signallingConnection else .other
  let provides := !(note after gnb "provides user data to the UE").isEmpty
  let stops := !(note after gnb "stops providing user data to the UE").isEmpty
  let encoded := (noted before menb "encodes CG-ConfigInfo").map ofOctets
  let holds := (content m.container).bind fun c => if encoded.contains c then some InterNodeMessage.cgConfigInfo else if c.take 3 != [false, false, false] then some .other else none
  let cpc := !(note before menb "has a Conditional PSCell Change triggered").isEmpty || !(note before gnb "has a Conditional PSCell Change triggered").isEmpty
  let aim := if !(note before menb "wants the release of the resources").isEmpty then some ReleaseAim.releaseOfResources else if !(note before menb "wants something else").isEmpty then some .other else none
  let confirms := !(note after gnb "confirms the release").isEmpty
  let watched := done.any fun a => a.node == menb && a.proto == "inside"
  let setup := before.any fun b => (b.message? menb gnb).any (·.is 36 .initiating) || (b.message? gnb menb).any (·.is 36 .initiating)
  let get := fun (l : List Step) (x y : String) (o : Outcome) (f : Pdu → Option Number) => l.filterMap fun b => (b.message? x y).bind fun q => if q.is 27 o then f q else none
  let r : Release := {
    sender := from_, receiver := to, request := m, aim := aim.getD .other, containerHolds := holds.getD .other
    allocatedMeNBIds := get before menb gnb .initiating fun q => (ueOf q).1
    allocatedExtensions := get before menb gnb .initiating fun q => (ueOf q).2
    allocatedSgNBIds := get before gnb menb .successful fun q => content (q.get 207 sgNBId)
    obtainedSgNBId := (aboutUe since gnb menb ue).any fun q => q.is 27 .successful && (content (q.get 207 sgNBId)).isSome
    configured, requestsForwarding := wanted, hostedWith := hosted, mnTerminated := terminated, cpcTriggered := cpc
    supportsContextKept := supports gnb "supports the UE Context Kept Indicator"
    supportsStatus := supports gnb "supports the status of transferred E-RABs" || !status.isEmpty
    supportsCpc := supports gnb "supports the release after a Conditional PSCell Change"
    supportsHistory := supports menb "supports the SCG UE History Information"
    providesUserData := provides, releases := released, confirms, acknowledge := ack
    forwards := if view == .userPlane then forwarded else forwarded ++ tunnels
    status, considersCpcExecuted := !(note after gnb "considers the Conditional PSCell Change executed").isEmpty
    countsTime := !(note done menb "starts counting the time since the release").isEmpty
    reportsTime := done.any fun a => a.proto == "s1ap" && a.to != gnb && (a.message? menb a.to).any fun q => (q.is 23 .successful || q.is 55 .initiating) && q.elements.any (·.id == 297)
    updatesHistory := !(note done menb "updates the UE History Information with the PSCell history").isEmpty }
  let known := match view with
    | .sending | .forwarding | .status => true
    | .identifiers => setup
    | .aim => aim.isSome
    | .container => holds.isSome
    | .configuration => (m.items.any fun i => configured.any (·.1 == i.eRabId)) || !wanted.isEmpty
    | .userPlane => !forwarded.isEmpty
    | .terminated => !terminated.isEmpty
    | .userData => provides || stops
    | .resources => !released.isEmpty
    | .confirmation => confirms
    | .hosting => !hosted.isEmpty
    | .cpc => cpc && (provides || stops)
    | .meNBAfter => watched
    | .history => watched && supports menb "supports the SCG UE History Information"
  let first := fun node => ((after.find? (·.node == node)).map (·.number)).getD s.number
  if known then return (match judged with | .request => s.number | .enGNB => first gnb | .meNB => first menb, r) else none
where sentStatus (after : List Step) (gnb menb : String) (ue : UeKey) : List (Number × Direction) :=
  -- in SN STATUS TRANSFER from the en-gNB, the MeNB UE X2AP ID is the New eNB UE X2AP ID
  after.flatMap fun a => match a.message? gnb menb with
    | some q => if content (q.get 9 meNBId) == ue.1 && content (q.get 155 idExtension) == ue.2 then statusItems q else []
    | none => []

/-- A release where everything the text speaks of is there and respected. -/
def goodRelease : Release where
  sender := .meNB
  receiver := .enGNB
  request := fullRequest
  aim := .releaseOfResources
  containerHolds := .cgConfigInfo
  allocatedMeNBIds := [.inRange 4095]
  allocatedExtensions := [.inRange 3]
  allocatedSgNBIds := [.inRange 70000]
  obtainedSgNBId := true
  configured := [(.inRange 5, ⟨.present, .notPresent, .present⟩), (.inRange 6, ⟨.notPresent, .present, .notPresent⟩)]
  requestsForwarding := [(.inRange 5, .ul), (.inRange 5, .dl)]
  hostedWith := [(.inRange 5, .am)]
  mnTerminated := [.inRange 5]
  cpcTriggered := true
  supportsContextKept := true
  supportsStatus := true
  supportsCpc := true
  supportsHistory := true
  providesUserData := false
  releases := [.signallingConnection]
  confirms := true
  acknowledge := some ⟨some (.inRange 70000), [(.inRange 5, .am)], true⟩
  forwards := [(.inRange 5, .ul, ⟨List.replicate 32 true, false, 1⟩), (.inRange 5, .dl, ⟨List.replicate 32 true, false, 2⟩)]
  status := [(.inRange 5, .ul), (.inRange 5, .dl)]
  considersCpcExecuted := true
  countsTime := true
  reportsTime := true
  updatesHistory := true

/-! ## The request, its sender and what its elements stand for (9.1.4.11) -/

abbrev releaseDirection : Rule Release where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB", "en-gNB"]
  applies _ := True
  demands r := r.sender = .meNB ∧ r.receiver = .enGNB
  respected := goodRelease
  broken := { goodRelease with sender := .enGNB, receiver := .meNB }
  respected_ok := by decide
  broken_ok := by decide
def releaseDirection.watch : Watch releaseDirection where read := releases .sending .request

/-- "to request the release of resources" -/
abbrev releaseAsksForRelease : Rule Release where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB"]
  applies _ := True
  demands r := r.aim = .releaseOfResources
  respected := goodRelease
  broken := { goodRelease with aim := .other }
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "What the MeNB wants is inside it. A packet shows only that it sent the message."
def releaseAsksForRelease.watch : Watch releaseAsksForRelease where read := releases .aim .request

/-- MeNB UE X2AP ID: "Allocated at the MeNB." -/
abbrev releaseMeNBId : Rule Release where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB"]
  applies r := (content r.request.meNBId).isSome
  demands r := (content r.request.meNBId).any (r.allocatedMeNBIds.contains ·) = true
  respected := goodRelease
  broken := { goodRelease with allocatedMeNBIds := [.inRange 1] }
  respected_ok := by decide
  broken_ok := by decide
def releaseMeNBId.watch : Watch releaseMeNBId where read := releases .identifiers .request

/-- SgNB UE X2AP ID: "Allocated at the en-gNB." -/
abbrev releaseSgNBId : Rule Release where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB", "en-gNB"]
  applies r := (content r.request.sgNBId).isSome
  demands r := (content r.request.sgNBId).any (r.allocatedSgNBIds.contains ·) = true
  respected := goodRelease
  broken := { goodRelease with allocatedSgNBIds := [.inRange 1] }
  respected_ok := by decide
  broken_ok := by decide
def releaseSgNBId.watch : Watch releaseSgNBId where read := releases .identifiers .request

/-- MeNB UE X2AP ID Extension: "Allocated at the MeNB". -/
abbrev releaseMeNBIdExtension : Rule Release where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB"]
  applies r := (content r.request.meNBIdExtension).isSome
  demands r := (content r.request.meNBIdExtension).any (r.allocatedExtensions.contains ·) = true
  respected := goodRelease
  broken := { goodRelease with allocatedExtensions := [] }
  respected_ok := by decide
  broken_ok := by decide
def releaseMeNBIdExtension.watch : Watch releaseMeNBIdExtension where read := releases .identifiers .request

/-- EN-DC Resource Configuration: "Indicates the PDCP and Lower Layer MCG/SCG configuration." -/
abbrev releaseShowsConfiguration : Rule Release where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB"]
  applies r := ∃ i ∈ r.request.items, ∃ c ∈ r.configured, c.1 = i.eRabId
  demands r := ∀ i ∈ r.request.items, ∀ c ∈ r.configured, c.1 = i.eRabId → i.configuration = c.2
  respected := goodRelease
  broken := { goodRelease with configured := [(.inRange 5, ⟨.present, .present, .present⟩)] }
  respected_ok := by decide
  broken_ok := by decide
def releaseShowsConfiguration.watch : Watch releaseShowsConfiguration where read := releases .configuration .request

/-- UL Forwarding GTP Tunnel Endpoint: "Identifies the transport bearer used for forwarding of UL PDUs". -/
abbrev releaseUlEndpoint : Rule Release where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB", "en-gNB"]
  applies r := ∃ t ∈ r.request.endpoints .ul, ∃ f ∈ r.forwards, f.1 = t.1 ∧ f.2.1 = .ul
  demands r := ∀ t ∈ r.request.endpoints .ul, ∀ f ∈ r.forwards, f.1 = t.1 ∧ f.2.1 = .ul → f.2.2 = t.2
  respected := goodRelease
  broken := { goodRelease with forwards := [(.inRange 5, .ul, ⟨List.replicate 32 true, false, 9⟩)] }
  respected_ok := by decide
  broken_ok := by decide
def releaseUlEndpoint.watch : Watch releaseUlEndpoint where read := releases .userPlane .enGNB

/-- DL Forwarding GTP Tunnel Endpoint: "Identifies the transport bearer used for forwarding of DL PDUs". -/
abbrev releaseDlEndpoint : Rule Release where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB", "en-gNB"]
  applies r := ∃ t ∈ r.request.endpoints .dl, ∃ f ∈ r.forwards, f.1 = t.1 ∧ f.2.1 = .dl
  demands r := ∀ t ∈ r.request.endpoints .dl, ∀ f ∈ r.forwards, f.1 = t.1 ∧ f.2.1 = .dl → f.2.2 = t.2
  respected := goodRelease
  broken := { goodRelease with forwards := [(.inRange 5, .dl, ⟨List.replicate 32 true, false, 9⟩)] }
  respected_ok := by decide
  broken_ok := by decide
def releaseDlEndpoint.watch : Watch releaseDlEndpoint where read := releases .userPlane .enGNB

/-- MeNB to SgNB Container: "Includes the CG-ConfigInfo message as defined in TS 38.331". A capture alone can only show that the octets are not one, by their first three bits. -/
abbrev releaseContainer : Rule Release where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB"]
  applies r := r.request.container.isSome
  demands r := r.containerHolds = .cgConfigInfo
  respected := goodRelease
  broken := { goodRelease with containerHolds := .other }
  respected_ok := by decide
  broken_ok := by decide
def releaseContainer.watch : Watch releaseContainer where read := releases .container .request

/-- An E-RAB that a node reconfigured as an MN-terminated bearer: whether that node is the target MeNB of the UE, and whether it was done before the SGNB RELEASE REQUEST was sent.
From: 36.423 9.1.4.11, 37.340 10.7.1 -/
structure BearerReconfiguration where
  eRabId : Number
  byTargetMeNB : Bool
  beforeRequest : Bool
deriving DecidableEq

/-- The E-RABs that an SGNB RELEASE REQUEST lists as transferred to the MeNB, and those that were reconfigured as MN-terminated bearers for the same UE.
From: 36.423 9.1.4.11 -/
structure TransferredBearers where
  listed : List Number
  reconfigured : List BearerReconfiguration
deriving DecidableEq

/-- The target MeNB is another node that asked the same en-gNB, before the request, for an SgNB addition with the SgNB UE X2AP ID of this UE, as 37.340 10.7.1 step 2 says.
A situation is given only when it is known and some node noted a reconfiguration; the notes name the UE by the identifier of the request. -/
def transferredBearers (es : List Event) : List (Nat × TransferredBearers) := (around [] (steps ["x2ap"] es)).filterMap fun (before, s, rest) => do
  let p ← s.message? s.node s.to
  let m ← releaseRequest p
  let id ← content m.sgNBId
  let ue := ueOf p
  let target ← before.findSome? fun b =>
    if b.node != s.node && (b.message? b.node s.to).any (fun q => q.is 27 .initiating && content (q.get 207 sgNBId) == some id) then some b.node else none
  let adds := fun (a : Step) => (a.message? s.node s.to).any fun q => q.is 27 .initiating && ueOf q == ue
  let found := fun (l : List Step) (early : Bool) => l.flatMap fun a =>
    (notesOn [a] a.node "reconfigures E-RAB as MN-terminated" ue).map fun d => (⟨noteERab d, a.node == target, early⟩ : BearerReconfiguration)
  let all := found (before.takeWhile fun a => !(adds a)) true ++ found (rest.takeWhile fun a => !(adds a)) false
  if all.isEmpty then none else return (s.number, ⟨m.transferredIds, all⟩)

/-- E-RABs transferred to MeNB: "Indicates the target MeNB reconfigured the listed E-RABs as MN-terminated bearers." The target MeNB did it, no other node, and had done it when the message says so. -/
abbrev releaseTransferredMeaning : Rule TransferredBearers where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB"]
  applies t := t.listed ≠ []
  demands t := ∀ e ∈ t.listed, ∃ c ∈ t.reconfigured, c.eRabId = e ∧ c.byTargetMeNB = true ∧ c.beforeRequest = true
  respected := ⟨[.inRange 5], [⟨.inRange 5, true, true⟩]⟩
  broken := ⟨[.inRange 5], [⟨.inRange 5, false, true⟩]⟩
  respected_ok := by decide
  broken_ok := by decide
def releaseTransferredMeaning.watch : Watch releaseTransferredMeaning where read := transferredBearers

/-! ## What the nodes do (8.7.9.2) -/

/-- How a MeNB initiated SgNB Release started: which node initiated it, and whether it did so by sending an SGNB RELEASE REQUEST.
From: 36.423 8.7.9.2 -/
structure ReleaseOpening where
  initiator : X2Node
  bySendingRequest : Bool
deriving DecidableEq

/-- Seen from the outcome of the procedure, acknowledgement or reject, when the EN-DC X2 Setup was seen before it. -/
def openings (es : List Event) : List (Nat × ReleaseOpening) := (around [] (steps ["x2ap"] es)).filterMap fun (before, s, _) => do
  let p ← s.message? s.node s.to
  let role ← roleOf before s.to s.node
  let opening := before.find? fun b => (b.message? s.to s.node).any fun q => q.is 31 .initiating && ueOf q == ueOf p
  let setup := before.any fun b => (b.message? s.to s.node).any (·.is 36 .initiating) || (b.message? s.node s.to).any (·.is 36 .initiating)
  if (p.is 31 .successful || p.is 31 .unsuccessful) && setup then return ((opening.map (·.number)).getD s.number, ⟨role, opening.isSome⟩) else none

/-- "The MeNB initiates the procedure by sending the SGNB RELEASE REQUEST message." -/
abbrev releaseInitiation : Rule ReleaseOpening where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .must
  actors := ["MeNB"]
  applies _ := True
  demands o := o.initiator = .meNB ∧ o.bySendingRequest = true
  respected := ⟨.meNB, true⟩
  broken := ⟨.meNB, false⟩
  respected_ok := by decide
  broken_ok := by decide
def releaseInitiation.watch : Watch releaseInitiation where read := openings

/-- "Upon reception of the SGNB RELEASE REQUEST message the en-gNB shall stop providing user data to the UE." -/
abbrev releaseStopsUserData : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .must
  actors := ["en-gNB"]
  applies _ := True
  demands r := r.providesUserData = false
  respected := goodRelease
  broken := { goodRelease with providesUserData := true }
  respected_ok := by decide
  broken_ok := by decide
def releaseStopsUserData.watch : Watch releaseStopsUserData where read := releases .userData .enGNB

/-- "The SgNB UE X2AP ID IE shall be included if it has been obtained from the en-gNB." -/
abbrev releaseIncludesObtainedId : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .must
  actors := ["MeNB"]
  applies r := r.obtainedSgNBId = true
  demands r := r.request.sgNBId.isSome
  respected := goodRelease
  broken := { goodRelease with request := { fullRequest with sgNBId := none } }
  respected_ok := by decide
  broken_ok := by decide
def releaseIncludesObtainedId.watch : Watch releaseIncludesObtainedId where read := releases .sending .request

/-- For each E-RAB whose PDCP entity was in the en-gNB and for which the MeNB requests forwarding, uplink or downlink, it gives the endpoint of that direction in the item of the E-RAB. -/
abbrev releaseGivesForwardingEndpoint : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .must
  actors := ["MeNB"]
  applies r := ∃ w ∈ r.requestsForwarding, ∃ c ∈ r.configured, c.1 = w.1 ∧ c.2.pdcpAtSgNB = .present
  demands r := ∀ w ∈ r.requestsForwarding, (∃ c ∈ r.configured, c.1 = w.1 ∧ c.2.pdcpAtSgNB = .present) → ∃ t ∈ r.request.endpoints w.2, t.1 = w.1
  respected := goodRelease
  broken := { goodRelease with requestsForwarding := [(.inRange 6, .ul)], configured := [(.inRange 6, ⟨.present, .notPresent, .present⟩)] }
  respected_ok := by decide
  broken_ok := by decide
def releaseGivesForwardingEndpoint.watch : Watch releaseGivesForwardingEndpoint where read := releases .configuration .request

/-- The endpoint is there "to indicate that the en-gNB should perform data forwarding of uplink/downlink packets for that E-RAB". -/
abbrev releaseForwards : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .should
  actors := ["en-gNB"]
  applies r := ∃ d ∈ [Direction.ul, .dl], r.request.endpoints d ≠ []
  demands r := ∀ d ∈ [Direction.ul, .dl], ∀ t ∈ r.request.endpoints d, ∃ f ∈ r.forwards, f.1 = t.1 ∧ f.2.1 = d
  respected := goodRelease
  broken := { goodRelease with forwards := [] }
  respected_ok := by decide
  broken_ok := by decide
def releaseForwards.watch : Watch releaseForwards where read := releases .forwarding .enGNB

/-- With the UE Context Kept Indicator "True", the en-gNB initiates the release of the resources of the signalling connection with the MeNB, and of nothing else. -/
abbrev releaseKeepsContext : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .must
  actors := ["en-gNB"]
  applies r := content r.request.contextKept = some .isTrue ∧ r.supportsContextKept = true
  demands r := r.releases ≠ [] ∧ ∀ x ∈ r.releases, x = .signallingConnection
  respected := goodRelease
  broken := { goodRelease with releases := [.signallingConnection, .other] }
  respected_ok := by decide
  broken_ok := by decide
def releaseKeepsContext.watch : Watch releaseKeepsContext where read := releases .resources .enGNB

/-- "If the en-gNB confirms the request to release en-gNB resources it shall send the SGNB RELEASE REQUEST ACKNOWLEDGE message to the MeNB." -/
abbrev releaseAcknowledged : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .must
  actors := ["en-gNB"]
  applies r := r.confirms = true
  demands r := r.acknowledge.isSome
  respected := goodRelease
  broken := { goodRelease with acknowledge := none }
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "That the en-gNB confirms the request is known outside only by the acknowledgement itself."
def releaseAcknowledged.watch : Watch releaseAcknowledged where read := releases .confirmation .enGNB

/-- The RLC Mode of an E-RAB in the acknowledgement is the mode the en-gNB used when it hosted the E-RAB. -/
abbrev releaseRlcMode : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .must
  actors := ["en-gNB"]
  applies r := ∃ a ∈ r.acknowledge, ∃ x ∈ a.rlcModes, ∃ h ∈ r.hostedWith, h.1 = x.1
  demands r := ∀ a ∈ r.acknowledge, ∀ x ∈ a.rlcModes, ∀ h ∈ r.hostedWith, h.1 = x.1 → h.2 = x.2
  respected := goodRelease
  broken := { goodRelease with hostedWith := [(.inRange 5, .umBidirectional)] }
  respected_ok := by decide
  broken_ok := by decide
def releaseRlcMode.watch : Watch releaseRlcMode where read := releases .hosting .enGNB

/-- What the MeNB does with the SgNB UE X2AP ID of the acknowledgement of a release.
From: 36.423 8.7.9.2 -/
structure AcknowledgedId where
  requestHadId : Bool
  acknowledgedId : Option Number
  usedByMeNB : Bool
deriving DecidableEq

/-- The MeNB uses the identifier when it notes so, or when it puts it in a later message about the UE although it had not obtained it before. -/
def acknowledgedIds (es : List Event) : List (Nat × AcknowledgedId) := (around [] (steps ["x2ap"] es)).filterMap fun (before, s, rest) => do
  let p ← s.message? s.node s.to
  let a ← releaseAcknowledge p
  let ue := ueOf p
  let asked ← (aboutUe before s.to s.node ue).findSome? releaseRequest
  let after := rest.takeWhile fun x => !((x.message? s.to s.node).any fun q => q.is 27 .initiating && ueOf q == ue)
  let had := (aboutUe before s.node s.to ue).any fun q => !(q.is 31 .successful) && content (q.get 207 sgNBId) == a.sgNBId
  let later := fun (x : Step) => !had && a.sgNBId.isSome && (x.message? s.to s.node).any fun q => ueOf q == ue && content (q.get 207 sgNBId) == a.sgNBId
  let uses := !(notesOn after s.to "uses the SgNB UE X2AP ID of the acknowledgement" ue).isEmpty || after.any later
  return (((after.find? (·.node == s.to)).map (·.number)).getD s.number, ⟨asked.sgNBId.isSome, a.sgNBId, uses⟩)

/-- "If the MeNB did not include the SgNB UE X2AP ID IE in the SGNB RELEASE REQUEST message, the MeNB shall ignore" it in the acknowledgement. -/
abbrev releaseIgnoresId : Rule AcknowledgedId where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .must
  actors := ["MeNB"]
  applies a := a.requestHadId = false ∧ a.acknowledgedId.isSome
  demands a := a.usedByMeNB = false
  respected := ⟨false, some (.inRange 7), false⟩
  broken := ⟨false, some (.inRange 7), true⟩
  respected_ok := by decide
  broken_ok := by decide
def releaseIgnoresId.watch : Watch releaseIgnoresId where read := acknowledgedIds

/-- "Upon successful completion of the procedure, the MeNB shall start counting time". The procedure is complete when the acknowledgement is there. -/
abbrev releaseCountsTime : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .must
  actors := ["MeNB"]
  applies r := r.acknowledge.isSome
  demands r := r.countsTime = true
  respected := goodRelease
  broken := { goodRelease with countsTime := false }
  respected_ok := by decide
  broken_ok := by decide
def releaseCountsTime.watch : Watch releaseCountsTime where read := releases .meNBAfter .meNB

/-- "so that information regarding time since Secondary Node Release may be transferred towards the MME as specified in TS 36.413" -/
abbrev releaseReportsTime : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩, ⟨"36.413", "9.2.1.143"⟩]
  strength := .may
  actors := ["MeNB"]
  applies r := r.acknowledge.isSome
  demands r := r.reportsTime = true
  respected := goodRelease
  broken := { goodRelease with reportsTime := false }
  respected_ok := by decide
  broken_ok := by decide
def releaseReportsTime.watch : Watch releaseReportsTime where read := releases .sending .meNB

/-- The SCG UE History Information of the acknowledgement is used to update the UE History Information with the PSCell history. -/
abbrev releaseUpdatesHistory : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .must
  actors := ["MeNB"]
  applies r := r.acknowledge.any (·.hasScgUeHistory) = true ∧ r.supportsHistory = true
  demands r := r.updatesHistory = true
  respected := goodRelease
  broken := { goodRelease with updatesHistory := false }
  respected_ok := by decide
  broken_ok := by decide
def releaseUpdatesHistory.watch : Watch releaseUpdatesHistory where read := releases .history .meNB

/-- Interaction with SN Status Transfer: for each E-RAB listed as transferred to the MeNB, the en-gNB includes the uplink and the downlink PDCP SN and HFN status. -/
abbrev releaseSendsStatus : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩]
  strength := .must
  actors := ["en-gNB"]
  applies r := content r.request.contextKept = some .isTrue ∧ r.request.transferred.isSome ∧ r.supportsStatus = true
  demands r := ∀ e ∈ r.request.transferredIds, (e, .ul) ∈ r.status ∧ (e, .dl) ∈ r.status
  respected := goodRelease
  broken := { goodRelease with status := [(.inRange 5, .ul)] }
  respected_ok := by decide
  broken_ok := by decide
def releaseSendsStatus.watch : Watch releaseSendsStatus where read := releases .status .enGNB

/-- Interaction with Data Forwarding Address Indication: the en-gNB considers that the Conditional PSCell Change has been executed, and acts as 37.340 10.5.1 says:
it stops providing user data to the UE and, where the request gives an address for it, starts data forwarding. -/
abbrev releaseAfterCpc : Rule Release where
  sources := [⟨"36.423", "8.7.9.2"⟩, ⟨"37.340", "10.5.1"⟩]
  strength := .must
  actors := ["en-gNB"]
  applies r := r.cpcTriggered = true ∧ r.supportsCpc = true
  demands r := r.considersCpcExecuted = true ∧ r.providesUserData = false ∧ ∀ d ∈ [Direction.ul, .dl], ∀ t ∈ r.request.endpoints d, ∃ f ∈ r.forwards, f.1 = t.1 ∧ f.2.1 = d
  respected := goodRelease
  broken := { goodRelease with considersCpcExecuted := false }
  respected_ok := by decide
  broken_ok := by decide
def releaseAfterCpc.watch : Watch releaseAfterCpc where read := releases .cpc .enGNB

end FiveG.X2ap
