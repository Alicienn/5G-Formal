import FiveG.Aper

/-! The MeNB initiated SgNB Release of X2AP: the message SGNB RELEASE REQUEST (36.423 9.1.4.11) and what both nodes do when it succeeds (36.423 8.7.9.2). -/
namespace FiveG.X2ap
open Aper

/-- The two nodes of EN-DC that X2 joins.
From: 36.423 3.1, 37.340 3.1 -/
inductive X2Node where
  | meNB
  | enGNB
deriving DecidableEq

/-- Uplink or downlink.
From: none, a plain word of the text -/
inductive Direction where
  | ul
  | dl
deriving DecidableEq

/-- Whether something is there, in the EN-DC resource configuration. The ASN.1 allows values added later, which the table does not show.
From: 36.423 9.2.108, 36.423 9.3.5 -/
inductive ResourcePresence where
  | present
  | notPresent
  | added
deriving DecidableEq

/-- Where the PDCP and the lower layers of an E-RAB are.
From: 36.423 9.2.108
Also: EN-DC Resource Configuration -/
structure ResourceConfiguration where
  pdcpAtSgNB : ResourcePresence
  mcgResources : ResourcePresence
  scgResources : ResourcePresence
deriving DecidableEq

/-- An end of a GTP tunnel: an address of 1 to 160 bits, unless its size is one added later, and a tunnel identifier of 4 octets.
From: 36.423 9.2.1
Also: GTP Tunnel Endpoint -/
structure TunnelEndpoint where
  address : List Bool
  otherSize : Bool
  teid : Nat
deriving DecidableEq

def TunnelEndpoint.allowed (t : TunnelEndpoint) : Bool := (t.otherSize || (decide (1 ≤ t.address.length) && decide (t.address.length ≤ 160))) && decide (t.teid < 4294967296)

/-- The choice Resource Configuration of an E-RAB to be released, with its tag.
From: 36.423 9.1.4.11 -/
inductive ReleaseChoice where
  | pdcpPresentInSN (ulForwarding dlForwarding : Option TunnelEndpoint)
  | pdcpNotPresentInSN
  | added
deriving DecidableEq

/-- What the tag says: PDCP present in SN, PDCP not present in SN, or a tag added later. -/
def ReleaseChoice.pdcpInSN : ReleaseChoice → Option Bool
  | .pdcpPresentInSN _ _ => some true
  | .pdcpNotPresentInSN => some false
  | .added => none

/-- An E-RAB to be released.
From: 36.423 9.1.4.11
Also: E-RABs To Be Released Item -/
structure ReleaseItem where
  eRabId : Number
  configuration : ResourceConfiguration
  choice : ReleaseChoice
deriving DecidableEq

/-- The endpoint given for one direction. -/
def ReleaseItem.endpoint (i : ReleaseItem) (d : Direction) : Option TunnelEndpoint :=
  match i.choice, d with
  | .pdcpPresentInSN u _, .ul => u
  | .pdcpPresentInSN _ x, .dl => x
  | _, _ => none

/-- A cause: the group (0 radio network, 1 transport, 2 protocol, 3 miscellaneous) and the place of the value in the group. `none` is one added after the extension mark.
From: 36.423 9.2.6, 36.423 9.3.5 -/
structure Cause where
  group : Option Nat
  value : Option Nat
deriving DecidableEq

/-- An E-RAB with a cause.
From: 36.423 9.2.28
Also: E-RAB List Item -/
structure ERabCause where
  eRabId : Number
  cause : Cause
deriving DecidableEq

/-- The UE Context Kept Indicator, whose only value is True until others are added.
From: 36.423 9.2.85 -/
inductive ContextKept where
  | isTrue
  | added
deriving DecidableEq

/-- A list of elements that each have their criticality.
From: none, a notation of ASN.1 -/
abbrev Listed (α : Type) := List (Field α)

/-- The message SGNB RELEASE REQUEST as received, before any check. An element that is not there is `none`.
`toBeReleased` holds every occurrence of the E-RABs To Be Released List.
From: 36.423 9.1.4.11, 36.423 9.3.4 -/
structure ReleaseRequest where
  messageType : Criticality
  meNBId : Option (Field Number)
  sgNBId : Option (Field Number)
  cause : Option (Field Cause)
  toBeReleased : List (Field (Listed ReleaseItem))
  contextKept : Option (Field ContextKept)
  meNBIdExtension : Option (Field Number)
  container : Option (Field (List Bool))
  transferred : Option (Field (Listed ERabCause))
deriving DecidableEq

/-- The E-RABs to be released that can be read. -/
def ReleaseRequest.items (r : ReleaseRequest) : List ReleaseItem := (r.toBeReleased.filterMap (·.value)).flatten.filterMap (·.value)
/-- The forwarding endpoints given, each with its E-RAB. -/
def ReleaseRequest.endpoints (r : ReleaseRequest) (d : Direction) : List (Number × TunnelEndpoint) := r.items.filterMap fun i => (i.endpoint d).map (i.eRabId, ·)
/-- The E-RABs transferred to the MeNB. -/
def ReleaseRequest.transferredIds (r : ReleaseRequest) : List Number := ((content r.transferred).getD []).filterMap fun i => i.value.map (·.eRabId)

/-- A list has from 1 to 256 items, each of which can be read and is as said. -/
def listOk {α : Type} (good : α → Bool) (l : Listed α) : Bool := decide (1 ≤ l.length) && decide (l.length ≤ 256) && l.all fun i => isOk (some i) good

/-! ## From the octets -/

def resourcePresence : Reader ResourcePresence := do
  match ← enumerated 2 1 with
  | some 0 => return .present
  | some _ => return .notPresent
  | none => return .added

def resourceConfiguration : Reader ResourceConfiguration := do
  let more ← flag
  let box ← flag
  let a ← resourcePresence
  let b ← resourcePresence
  let c ← resourcePresence
  skipContainer box
  skipAdded more
  return ⟨a, b, c⟩

def tunnelEndpoint : Reader TunnelEndpoint := do
  let more ← flag
  let box ← flag
  let other ← flag
  let size ← if other then length else (· + 1) <$> nat 8
  align
  let address ← bits size
  let teid ← octets 4
  skipContainer box
  skipAdded more
  return ⟨address, other, Aper.toNat teid⟩

def optional {α : Type} (there : Bool) (r : Reader α) : Reader (Option α) := do
  if there then return some (← r) else return none

def eRabId : Reader Number := extensible (nat 4)

def releaseChoice : Reader ReleaseChoice := do
  if ← flag then
    let _ ← nat 7
    let _ ← sized
    return .added
  let notPresent ← flag
  let more ← flag
  if notPresent then
    let box ← flag
    skipContainer box
    skipAdded more
    return .pdcpNotPresentInSN
  let u ← flag
  let d ← flag
  let box ← flag
  let ul ← optional u tunnelEndpoint
  let dl ← optional d tunnelEndpoint
  skipContainer box
  skipAdded more
  return .pdcpPresentInSN ul dl

def releaseItem : Reader ReleaseItem := do
  let more ← flag
  let box ← flag
  let e ← eRabId
  let c ← resourceConfiguration
  let r ← releaseChoice
  skipContainer box
  skipAdded more
  return ⟨e, c, r⟩

def cause : Reader Cause := do
  if ← flag then
    let _ ← nat 7
    let _ ← sized
    return ⟨none, none⟩
  match ← nat 2 with
  | 0 => return ⟨some 0, ← enumerated 22 5⟩
  | 1 => return ⟨some 1, ← enumerated 2 1⟩
  | 2 => return ⟨some 2, ← enumerated 7 3⟩
  | _ => return ⟨some 3, ← enumerated 5 3⟩

def eRabCause : Reader ERabCause := do
  let more ← flag
  let box ← flag
  let e ← eRabId
  let c ← cause
  skipContainer box
  skipAdded more
  return ⟨e, c⟩

def contextKept : Reader ContextKept := do
  match ← enumerated 1 0 with
  | some _ => return .isTrue
  | none => return .added

/-- A list of up to maxnoofBearers = 256 elements. -/
def listed {α : Type} (r : Reader α) : Reader (Listed α) := do
  let n ← octets 1
  return (← times element (Aper.toNat n + 1)).map (·.read r)

def meNBId : Reader Number := .inRange <$> oneOrTwoOctets 0 true
def sgNBId : Reader Number := .inRange <$> upToFourOctets 0
def idExtension : Reader Number := extensible (oneOrTwoOctets 0 true)

def releaseRequest (p : Pdu) : Option ReleaseRequest :=
  if p.is 31 .initiating then some ⟨p.criticality, p.get 111 meNBId, p.get 207 sgNBId, p.get 5 cause, (p.elements.filter (·.id == 231)).map (·.read (listed releaseItem)),
    p.get 154 contextKept, p.get 157 idExtension, p.get 206 sized, p.get 339 (listed eRabCause)⟩ else none

/-- Each SGNB RELEASE REQUEST of a capture, with its number. -/
def releaseRequests (es : List Event) : List (Nat × ReleaseRequest) := (steps ["x2ap"] es).filterMap fun s =>
  match s.what with
  | .message p => (releaseRequest p).map (s.number, ·)
  | _ => none

/-! ## SGNB RELEASE REQUEST: the table (9.1.4.11) -/

def fullItem : ReleaseItem where
  eRabId := .inRange 5
  configuration := ⟨.present, .notPresent, .present⟩
  choice := .pdcpPresentInSN (some ⟨List.replicate 32 true, false, 1⟩) (some ⟨List.replicate 32 true, false, 2⟩)

/-- A request with every element. -/
def fullRequest : ReleaseRequest where
  messageType := .ignore
  meNBId := some ⟨.reject, some (.inRange 4095)⟩
  sgNBId := some ⟨.reject, some (.inRange 70000)⟩
  cause := some ⟨.ignore, some ⟨some 0, none⟩⟩
  toBeReleased := [⟨.ignore, some [⟨.ignore, some fullItem⟩, ⟨.ignore, some ⟨.inRange 6, ⟨.notPresent, .present, .notPresent⟩, .pdcpNotPresentInSN⟩⟩]⟩]
  contextKept := some ⟨.ignore, some .isTrue⟩
  meNBIdExtension := some ⟨.reject, some (.inRange 3)⟩
  container := some ⟨.reject, some (List.replicate 16 false)⟩
  transferred := some ⟨.ignore, some [⟨.ignore, some ⟨.inRange 5, ⟨some 0, some 21⟩⟩⟩]⟩

/-- The rows marked M at the top of the table, but the Message Type, for which see `releaseType`. For those of an item, see `releaseTypes`: an item without them cannot be read. -/
abbrev releaseMandatory : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB"]
  applies _ := True
  demands m := m.meNBId.isSome ∧ m.cause.isSome
  respected := fullRequest
  broken := { fullRequest with cause := none }
  respected_ok := by decide
  broken_ok := by decide
def releaseMandatory.watch : Watch releaseMandatory where read := releaseRequests

abbrev releaseMayGiveSgNBId : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .may
  actors := ["MeNB"]
  applies _ := True
  demands m := m.sgNBId.isSome
  respected := fullRequest
  broken := { fullRequest with sgNBId := none }
  respected_ok := by decide
  broken_ok := by decide
def releaseMayGiveSgNBId.watch : Watch releaseMayGiveSgNBId where read := releaseRequests

abbrev releaseMayListERabs : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .may
  actors := ["MeNB"]
  applies _ := True
  demands m := m.toBeReleased ≠ []
  respected := fullRequest
  broken := { fullRequest with toBeReleased := [] }
  respected_ok := by decide
  broken_ok := by decide
def releaseMayListERabs.watch : Watch releaseMayListERabs where read := releaseRequests

/-- The row of the UL Forwarding GTP Tunnel Endpoint, optional under the tag "PDCP present in SN". -/
abbrev releaseMayGiveUlEndpoint : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .may
  actors := ["MeNB"]
  applies m := ∃ i ∈ m.items, i.configuration.pdcpAtSgNB = .present
  demands m := ∃ i ∈ m.items, i.configuration.pdcpAtSgNB = .present ∧ (i.endpoint .ul).isSome
  respected := fullRequest
  broken := { fullRequest with toBeReleased := [⟨.ignore, some [⟨.ignore, some { fullItem with choice := .pdcpPresentInSN none none }⟩]⟩] }
  respected_ok := by decide
  broken_ok := by decide
def releaseMayGiveUlEndpoint.watch : Watch releaseMayGiveUlEndpoint where read := releaseRequests

/-- The row of the DL Forwarding GTP Tunnel Endpoint. -/
abbrev releaseMayGiveDlEndpoint : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .may
  actors := ["MeNB"]
  applies m := ∃ i ∈ m.items, i.configuration.pdcpAtSgNB = .present
  demands m := ∃ i ∈ m.items, i.configuration.pdcpAtSgNB = .present ∧ (i.endpoint .dl).isSome
  respected := fullRequest
  broken := { fullRequest with toBeReleased := [⟨.ignore, some [⟨.ignore, some { fullItem with choice := .pdcpPresentInSN none none }⟩]⟩] }
  respected_ok := by decide
  broken_ok := by decide
def releaseMayGiveDlEndpoint.watch : Watch releaseMayGiveDlEndpoint where read := releaseRequests

abbrev releaseMayKeepContext : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .may
  actors := ["MeNB"]
  applies _ := True
  demands m := m.contextKept.isSome
  respected := fullRequest
  broken := { fullRequest with contextKept := none }
  respected_ok := by decide
  broken_ok := by decide
def releaseMayKeepContext.watch : Watch releaseMayKeepContext where read := releaseRequests

abbrev releaseMayExtendMeNBId : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .may
  actors := ["MeNB"]
  applies _ := True
  demands m := m.meNBIdExtension.isSome
  respected := fullRequest
  broken := { fullRequest with meNBIdExtension := none }
  respected_ok := by decide
  broken_ok := by decide
def releaseMayExtendMeNBId.watch : Watch releaseMayExtendMeNBId where read := releaseRequests

abbrev releaseMayCarryContainer : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .may
  actors := ["MeNB"]
  applies _ := True
  demands m := m.container.isSome
  respected := fullRequest
  broken := { fullRequest with container := none }
  respected_ok := by decide
  broken_ok := by decide
def releaseMayCarryContainer.watch : Watch releaseMayCarryContainer where read := releaseRequests

abbrev releaseMayListTransferred : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .may
  actors := ["MeNB"]
  applies _ := True
  demands m := m.transferred.isSome
  respected := fullRequest
  broken := { fullRequest with transferred := none }
  respected_ok := by decide
  broken_ok := by decide
def releaseMayListTransferred.watch : Watch releaseMayListTransferred where read := releaseRequests

/-- The column "IE type and reference", with the elements it refers to. An item that lacks an E-RAB ID, a configuration or the choice cannot be read, and so is refused here. -/
abbrev releaseTypes : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB"]
  applies _ := True
  demands m := isOk m.meNBId (·.allowed 0 4095) ∧ isOk m.sgNBId (·.allowed 0 4294967295) ∧ isOk m.cause (fun _ => true) ∧
    (∀ l ∈ m.toBeReleased, isOk (some l) (listOk fun i => i.eRabId.allowed 0 15 && (i.endpoint .ul).all (·.allowed) && (i.endpoint .dl).all (·.allowed))) ∧
    isOk m.contextKept (fun _ => true) ∧ isOk m.meNBIdExtension (·.allowed 0 4095) ∧ isOk m.container (fun _ => true) ∧
    isOk m.transferred (listOk (·.eRabId.allowed 0 15))
  respected := fullRequest
  broken := { fullRequest with meNBId := some ⟨.reject, some (.inRange 4096)⟩ }
  respected_ok := by decide
  broken_ok := by decide
def releaseTypes.watch : Watch releaseTypes where read := releaseRequests

/-- The column "Range": the list at most once, with 1 to maxnoofBearers = 256 items. -/
abbrev releaseRange : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB"]
  applies _ := True
  demands m := m.toBeReleased.length ≤ 1 ∧ ∀ l ∈ m.toBeReleased, isOk (some l) fun items => decide (1 ≤ items.length) && decide (items.length ≤ 256)
  respected := fullRequest
  broken := { fullRequest with toBeReleased := fullRequest.toBeReleased ++ fullRequest.toBeReleased }
  respected_ok := by decide
  broken_ok := by decide
def releaseRange.watch : Watch releaseRange where read := releaseRequests

/-- The column "Assigned Criticality". Each item of the list has its own, always `ignore`. -/
abbrev releaseCriticality : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB"]
  applies _ := True
  demands m := m.messageType = .ignore ∧ hasCriticality m.meNBId .reject ∧ hasCriticality m.sgNBId .reject ∧ hasCriticality m.cause .ignore ∧
    (∀ l ∈ m.toBeReleased, l.criticality = .ignore ∧ ∀ i ∈ l.value.getD [], i.criticality = .ignore) ∧ hasCriticality m.contextKept .ignore ∧
    hasCriticality m.meNBIdExtension .reject ∧ hasCriticality m.container .reject ∧ hasCriticality m.transferred .ignore
  respected := fullRequest
  broken := { fullRequest with cause := some ⟨.reject, some ⟨some 0, none⟩⟩ }
  respected_ok := by decide
  broken_ok := by decide
def releaseCriticality.watch : Watch releaseCriticality where read := releaseRequests

/-- "This choice tag is used if the PDCP at SgNB IE in the EN-DC Resource Configuration IE is set to the value" present, or not present. -/
abbrev releaseChoiceTag : Rule ReleaseRequest where
  sources := [⟨"36.423", "9.1.4.11"⟩]
  strength := .must
  actors := ["MeNB"]
  applies m := ∃ i ∈ m.items, i.configuration.pdcpAtSgNB = .present ∨ i.configuration.pdcpAtSgNB = .notPresent
  demands m := ∀ i ∈ m.items, (i.configuration.pdcpAtSgNB = .present → i.choice.pdcpInSN = some true) ∧ (i.configuration.pdcpAtSgNB = .notPresent → i.choice.pdcpInSN = some false)
  respected := fullRequest
  broken := { fullRequest with toBeReleased := [⟨.ignore, some [⟨.ignore, some { fullItem with choice := .pdcpNotPresentInSN }⟩]⟩] }
  respected_ok := by decide
  broken_ok := by decide
def releaseChoiceTag.watch : Watch releaseChoiceTag where read := releaseRequests

/-- The row Message Type: procedure code 31, initiating message, is what says that a PDU is this message. -/
abbrev releaseType : Rule Naming where
  sources := [⟨"36.423", "9.1.4.11"⟩, ⟨"36.423", "9.2.13"⟩]
  strength := .must
  actors := ["MeNB"]
  applies x := x.name = "SGNB RELEASE REQUEST"
  demands x := x.sent.any (·.is 31 .initiating) = true
  respected := ⟨"SGNB RELEASE REQUEST", some ⟨.initiating, 31, .ignore, []⟩⟩
  broken := ⟨"SGNB RELEASE REQUEST", some ⟨.initiating, 32, .ignore, []⟩⟩
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "A packet is known to be this message only by its Message Type: which message its sender meant is inside the sender."
def releaseType.watch : Watch releaseType where read := namings "SGNB RELEASE REQUEST" "sends SGNB RELEASE REQUEST"

end FiveG.X2ap
