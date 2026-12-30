import FiveG.Ngap.Changes

/-! The transport of NAS messages (38.413 8.6): what the NG-RAN node and the AMF send, and what they conclude from it. -/
namespace FiveG.Ngap

/-- The last message of the UE with one of these names. -/
def UeView.lastOf (u : UeView) (names : List String) : Option SentMessage := (names.filterMap u.sent).foldl (fun b x => match b with | some y => if y.number < x.number then some x else b | none => some x) none
/-- The last of these messages that this node received. -/
def UeView.lastTo (u : UeView) (n : String) (names : List String) : Option SentMessage := (names.filterMap fun x => (u.sent x).filter (·.target == n)).foldl (fun b x => match b with | some y => if y.number < x.number then some x else b | none => some x) none

/-- A rerouted INITIAL UE MESSAGE, for the UE: one sent after a REROUTE NAS REQUEST. -/
def UeView.reroute (u : UeView) : Option SentMessage := (u.sent rerouteNas).filter fun r => u.sentAt initialUe < r.number

/-! ## Forwarding NAS messages -/

/-- A NAS message received by the NG-RAN node, from the UE or in a DOWNLINK NAS TRANSPORT for the UE, and the one that it passes on.
From: 38.413 8.6.1.2, 38.413 8.6.2.2, 38.413 8.6.3.2 -/
structure NasPassedOn where
  message : String
  received : Option (List UInt8)
  passedOn : List UInt8
deriving DecidableEq

/-- The NG-RAN node transfers the NAS message without interpretation: what it passes on is what it received. -/
abbrev passesNasUnchanged : Rule NasPassedOn where
  sources := [⟨"38.413", "8.6.1.2"⟩, ⟨"38.413", "8.6.2.2"⟩, ⟨"38.413", "8.6.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message ∈ ["INITIAL UE MESSAGE", "DOWNLINK NAS TRANSPORT", "UPLINK NAS TRANSPORT"]
  demands x := x.received = some x.passedOn
  respected := ⟨uplinkNas, some [126, 0], [126, 0]⟩
  broken := ⟨downlinkNas, some [126, 0], [126, 1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesNasUnchanged.watch : Watch passesNasUnchanged where
  read es := observe (fun m => each [initialUe, uplinkNas] fun x => (m.sending x).bind fun s => (octetsIn s.message.ies "NAS-PDU").bind fun o =>
      if m.was.nasCount == 0 || (x == initialUe && m.was.reroute.isSome) then none else some ⟨x, if m.was.nas.contains o then some o else m.was.nas.head?, o⟩) es ++
    (nasForUe es).filterMap fun (n, x) => if x.request == downlinkNas then x.passed.map fun o => (n, ⟨downlinkNas, x.received, o⟩) else none

/-- A NAS message received from the radio interface, to be forwarded to an AMF. `first`: it is the first one from this UE. `connection`: the UE has a UE-associated logical NG-connection to the AMF. `forwardedIn`: the message that forwards it, `none` if none did although the node had the time.
From: 38.413 8.6.1.1, 38.413 8.6.3.1 -/
structure NasForwarded where
  first : Bool
  connection : Bool
  forwardedIn : Option String
deriving DecidableEq

/-- With a connection, the NAS message goes in an UPLINK NAS TRANSPORT message; the first one, without a connection, in an INITIAL UE MESSAGE message. -/
abbrev forwardsNasInTheRightMessage : Rule NasForwarded where
  sources := [⟨"38.413", "8.6.1.1"⟩, ⟨"38.413", "8.6.1.2"⟩, ⟨"38.413", "8.6.3.1"⟩, ⟨"38.413", "8.6.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.connection = true ∨ x.first = true
  demands x := x.forwardedIn = some (if x.connection = true then "UPLINK NAS TRANSPORT" else "INITIAL UE MESSAGE")
  respected := ⟨true, false, some initialUe⟩
  broken := ⟨false, true, some initialUe⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardsNasInTheRightMessage.watch : Watch forwardsNasInTheRightMessage where
  read := observe fun m =>
    let u := m.was; let of (x : Option String) : NasForwarded := ⟨u.nasCount == 1, u.connection.isSome, x⟩
    (match m.anySending with
      | some s => if (s.message.name == uplinkNas || s.message.name == initialUe && u.reroute.isNone) && !u.nas.isEmpty then [of (some s.message.name)] else []
      | none => []) ++
    match m.telling "settled" with
      | some (n, _) => if (m.node n).isRan then u.nas.map fun _ => of none else []
      | none => []

/-- A message that carries a NAS message, or sets up the UE context, when it is sent. `connection`: a UE-associated logical NG-connection exists for the UE. `initialMessage`: the NG-RAN node sent an INITIAL UE MESSAGE for the UE before, to this AMF or over another NG interface instance. `rerouted`: the message is sent again after a REROUTE NAS REQUEST.
From: 38.413 8.3.1.1, 38.413 8.6.1.1, 38.413 8.6.2.1, 38.413 8.6.3.1 -/
structure NasTransportUsed where
  message : String
  connection : Bool
  initialMessage : Bool
  rerouted : Bool
deriving DecidableEq

/-- UPLINK NAS TRANSPORT is for a UE with a connection; DOWNLINK NAS TRANSPORT and INITIAL CONTEXT SETUP REQUEST for one with a connection, or for which an INITIAL UE MESSAGE was sent; INITIAL UE MESSAGE is for the first NAS message, so for a UE without a connection. -/
abbrev usesNasTransportWhenItApplies : Rule NasTransportUsed where
  sources := [⟨"38.413", "8.3.1.1"⟩, ⟨"38.413", "8.6.1.1"⟩, ⟨"38.413", "8.6.2.1"⟩, ⟨"38.413", "8.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ ["UPLINK NAS TRANSPORT", "DOWNLINK NAS TRANSPORT", "INITIAL CONTEXT SETUP REQUEST"] ∨ (x.message = "INITIAL UE MESSAGE" ∧ x.rerouted = false)
  demands x := if x.message = "UPLINK NAS TRANSPORT" then x.connection = true else if x.message ∈ ["DOWNLINK NAS TRANSPORT", "INITIAL CONTEXT SETUP REQUEST"] then x.connection = true ∨ x.initialMessage = true else x.connection = false
  respected := ⟨downlinkNas, false, true, false⟩
  broken := ⟨downlinkNas, false, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesNasTransportWhenItApplies.watch : Watch usesNasTransportWhenItApplies where
  read := observe fun m => each [initialUe, downlinkNas, uplinkNas, contextSetup.request] fun x => (m.sending x).map fun _ => ⟨x, m.was.connection.isSome, (m.was.sent initialUe).isSome, m.was.reroute.isSome⟩

/-! ## Identifiers and connection -/

/-- The identifier that a node gives to a UE without a UE-associated logical NG-connection, in this message. `included`: the message has it. `usedForAnotherUe`: the node has already allocated the same to another UE.
From: 38.413 8.3.6.2, 38.413 8.3.8.2, 38.413 8.6.1.2, 38.413 8.6.2.2, 38.413 8.14.2.2 -/
structure IdentifierAllocated where
  message : String
  identifier : String
  included : Bool
  usedForAnotherUe : Bool
deriving DecidableEq

/-- The NG-RAN node allocates a unique RAN UE NGAP ID and includes it in the INITIAL UE MESSAGE or the RAN CP RELOCATION INDICATION; the AMF, without a connection, a unique AMF UE NGAP ID in the DOWNLINK NAS TRANSPORT, the CONNECTION ESTABLISHMENT INDICATION or the UE RADIO CAPABILITY CHECK REQUEST. -/
abbrev allocatesUniqueIdentifier : Rule IdentifierAllocated where
  sources := [⟨"38.413", "8.3.6.2"⟩, ⟨"38.413", "8.3.8.2"⟩, ⟨"38.413", "8.6.1.2"⟩, ⟨"38.413", "8.6.2.2"⟩, ⟨"38.413", "8.14.2.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := (x.message, x.identifier) ∈ [("RAN CP RELOCATION INDICATION", "RAN UE NGAP ID"), ("CONNECTION ESTABLISHMENT INDICATION", "AMF UE NGAP ID"), ("INITIAL UE MESSAGE", "RAN UE NGAP ID"), ("DOWNLINK NAS TRANSPORT", "AMF UE NGAP ID"), ("UE RADIO CAPABILITY CHECK REQUEST", "AMF UE NGAP ID")]
  demands x := x.included = true ∧ x.usedForAnotherUe = false
  respected := ⟨initialUe, "RAN UE NGAP ID", true, false⟩
  broken := ⟨downlinkNas, "AMF UE NGAP ID", true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatesUniqueIdentifier.watch : Watch allocatesUniqueIdentifier where
  read := observe fun m => each [(initialUe, "RAN UE NGAP ID"), (ranRelocation, "RAN UE NGAP ID"), (downlinkNas, "AMF UE NGAP ID"), (establishment, "AMF UE NGAP ID"), (capabilityCheck, "AMF UE NGAP ID")] fun (x, i) => (m.sending x).bind fun s => if x != ranRelocation && m.was.connection.isSome then none else
    let id := numberIn s.message.ies i; some ⟨x, i, id.isSome, (id.bind ((m.node s.source).ids[·]?)).any (· != m.ue)⟩

/-- A DOWNLINK NAS TRANSPORT, an INITIAL CONTEXT SETUP REQUEST, a TRACE START or a UE RADIO CAPABILITY CHECK REQUEST, for a UE without a UE-associated logical NG-connection, with the AMF UE NGAP ID IE or not, and whether the NG-RAN node establishes the connection by receiving it.
From: 38.413 8.3.1.2, 38.413 8.6.2.2, 38.413 8.11.1.1, 38.413 8.14.2.2 -/
structure ConnectionEstablishment where
  message : String
  amfIdentifier : Bool
  establishes : Bool
deriving DecidableEq

/-- The connection is established at the reception of an INITIAL CONTEXT SETUP REQUEST or a TRACE START in any case, and of a DOWNLINK NAS TRANSPORT or a UE RADIO CAPABILITY CHECK REQUEST with the AMF UE NGAP ID. -/
abbrev establishesConnectionByDownlinkNas : Rule ConnectionEstablishment where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.6.2.2"⟩, ⟨"38.413", "8.11.1.1"⟩, ⟨"38.413", "8.14.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message ∈ ["INITIAL CONTEXT SETUP REQUEST", "TRACE START"] ∨ (x.message ∈ ["DOWNLINK NAS TRANSPORT", "UE RADIO CAPABILITY CHECK REQUEST"] ∧ x.amfIdentifier = true)
  demands x := x.establishes = true
  respected := ⟨downlinkNas, true, true⟩
  broken := ⟨downlinkNas, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishesConnectionByDownlinkNas.watch : Watch establishesConnectionByDownlinkNas where
  read := observe fun m => match m.telling "establishes the connection", m.was.lastOf [downlinkNas, contextSetup.request, traceStart, capabilityCheck] with
    | some (_, a), some s => if s.connected then [] else [⟨s.message.name, has s.message.ies "AMF UE NGAP ID", a.yes⟩]
    | _, _ => []

/-! ## What the first message says of the UE -/

/-- An IE that the NG-RAN node received from the radio interface, and the one of the same name in its INITIAL UE MESSAGE. `nodeSelection`: the node supports the NAS Node Selection Function, `none` if it is not known.
From: 38.413 8.6.1.2 -/
structure RadioIe where
  received : Ie
  nodeSelection : Option Bool
  sent : Option Ie
deriving DecidableEq

/-- The 5G-S-TMSI is included in any case; the GUAMI, the GUAMI Type and the Requested NSSAI if the node does not support the NAS Node Selection Function. -/
abbrev includesWhatTheRadioGave : Rule RadioIe where
  sources := [⟨"38.413", "8.6.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.received.name = "5G-S-TMSI" ∨ (x.nodeSelection = some false ∧ x.received.name ∈ ["GUAMI", "GUAMI Type", "Requested NSSAI"])
  demands x := x.sent = some x.received
  respected := ⟨num "5G-S-TMSI" 77, some true, some (num "5G-S-TMSI" 77)⟩
  broken := ⟨num "GUAMI" 3, some false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def includesWhatTheRadioGave.watch : Watch includesWhatTheRadioGave where
  read := observe fun m => match m.sending initialUe with
    | some s => m.was.told.flatMap fun (_, a) => if a.what == "receives from the radio interface" then a.ies.map fun i => ⟨i, m.supportOf s.source "NAS Node Selection Function", get s.message.ies i.name⟩ else []
    | none => []

/-- With network sharing, the network that the UE selected and what the User Location Information IE of the INITIAL UE MESSAGE says. `nid`: the selected NID, for an SNPN. `inTai`: the PLMN Identity IE within the TAI IE. `inNtnTai`: the Serving PLMN IE within the NR NTN TAI Information IE. `inNid`: the NID IE. Each identity is a number.
From: 38.413 8.6.1.2 -/
structure SelectedNetwork where
  ntn : Bool
  plmn : Nat
  nid : Option Nat
  inTai : Option Nat
  inNtnTai : Option Nat
  inNid : Option Nat
deriving DecidableEq

/-- The selected PLMN is in the TAI IE, or for NTN in the NR NTN TAI Information IE; the selected SNPN is in the PLMN Identity IE within the TAI IE and in the NID IE. -/
abbrev indicatesSelectedNetwork : Rule SelectedNetwork where
  sources := [⟨"38.413", "8.6.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := if x.nid ≠ none then x.inTai = some x.plmn ∧ x.inNid = x.nid else if x.ntn = true then x.inNtnTai = some x.plmn else x.inTai = some x.plmn
  respected := ⟨false, 20895, none, some 20895, none, none⟩
  broken := ⟨false, 20895, some 4, some 20895, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The IEs of the User Location Information, whichever choice it is. -/
def locationIes (l : List Ie) : List Ie := (partsIn l "User Location Information").flatMap fun i => i :: i.parts
def indicatesSelectedNetwork.watch : Watch indicatesSelectedNetwork where
  read := observe fun m => match m.sending initialUe, m.was.act "selected network" with
    | some s, some (_, a) => let l := locationIes s.message.ies
        (numberIn a.ies "PLMN Identity").toList.map fun p => ⟨a.yes, p, numberIn a.ies "NID", numberIn (partsIn l "TAI") "PLMN Identity", numberIn (partsIn l "NR NTN TAI Information") "Serving PLMN", numberIn l "NID"⟩
    | _, _ => []

/-! ## Procedures that a message triggers -/

/-- An IE that asks for another procedure, once its receiver has had the time that it needs. `retrieved`: UE capability related information was successfully retrieved from the UE. `procedure`: the first message of the other procedure. `started`: the receiver sent it.
From: 38.413 8.6.1.2, 38.413 8.6.2.2 -/
structure ProcedureAsked where
  message : String
  asks : String
  value : Option String
  retrieved : Bool
  procedure : String
  started : Bool
deriving DecidableEq

/-- UE Context Request: the AMF triggers an Initial Context Setup procedure. UE Capability Info Request "requested", if the capabilities were retrieved: the NG-RAN node triggers the UE Radio Capability Info Indication procedure. -/
abbrev startsTheProcedureAsked : Rule ProcedureAsked where
  sources := [⟨"38.413", "8.6.1.2"⟩, ⟨"38.413", "8.6.2.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := (x.message = "INITIAL UE MESSAGE" ∧ x.asks = "UE Context Request" ∧ x.procedure = "INITIAL CONTEXT SETUP REQUEST") ∨
    (x.message = "DOWNLINK NAS TRANSPORT" ∧ x.asks = "UE Capability Info Request" ∧ x.value = some "requested" ∧ x.retrieved = true ∧ x.procedure = "UE RADIO CAPABILITY INFO INDICATION")
  demands x := x.started = true
  respected := ⟨initialUe, "UE Context Request", some "requested", false, "INITIAL CONTEXT SETUP REQUEST", true⟩
  broken := ⟨downlinkNas, "UE Capability Info Request", some "requested", true, "UE RADIO CAPABILITY INFO INDICATION", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsTheProcedureAsked.watch : Watch startsTheProcedureAsked where
  read := observe fun m => match m.telling "settled" with
    | some (n, _) => each [(initialUe, "UE Context Request", "INITIAL CONTEXT SETUP REQUEST"), (downlinkNas, "UE Capability Info Request", "UE RADIO CAPABILITY INFO INDICATION")] fun (x, i, next) =>
        ((m.was.sent x).filter fun s => s.target == n && has s.message.ies i).map fun s => ⟨x, i, wordIn s.message.ies i, m.was.says s.number "UE capability retrieved" == some true, next, s.number < m.was.sentAt next⟩
    | none => []

/-! ## Procedures considered as failed -/

/-- An INITIAL UE MESSAGE at an AMF that expects the 5G-S-TMSI IE in it, or does not.
From: 38.413 8.6.1.3 -/
structure ExpectedTmsi where
  expected : Bool
  received : Bool
  consideredFailed : Bool
deriving DecidableEq

abbrev missingTmsiFails : Rule ExpectedTmsi where
  sources := [⟨"38.413", "8.6.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.expected = true ∧ x.received = false
  demands x := x.consideredFailed = true
  respected := ⟨true, false, true⟩
  broken := ⟨true, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingTmsiFails.watch : Watch missingTmsiFails where
  read := observe fun m => match m.telling "considers failed", m.was.sent initialUe with
    | some (_, a), some s => if a.detail != initialUe then [] else (m.was.act "expects" none none "5G-S-TMSI").toList.map fun (_, e) => ⟨e.yes, has s.message.ies "5G-S-TMSI", a.yes⟩
    | _, _ => []

/-- The S-NSSAIs of the Allowed NSSAI IE and of the Partially Allowed NSSAI IE that came in one message (none if the IE is absent), and whether the receiver considers the procedure as failed.
From: 38.413 8.3.1.4, 38.413 8.3.6.3, 38.413 8.3.10.3, 38.413 8.6.1.3, 38.413 8.6.2.3, 38.413 8.6.5.3, 38.413 8.4.2.4, 38.413 8.4.4.4 -/
structure NssaisReceived where
  message : String
  allowed : List Ie
  partiallyAllowed : List Ie
  consideredFailed : Bool
deriving DecidableEq

/-- More than eight S-NSSAIs in total, or one that is both allowed and partially allowed: the AMF, for an INITIAL UE MESSAGE, and the NG-RAN node, for the other messages, consider the procedure as failed. -/
abbrev contradictoryNssaiFails : Rule NssaisReceived where
  sources := [⟨"38.413", "8.3.1.4"⟩, ⟨"38.413", "8.3.6.3"⟩, ⟨"38.413", "8.3.10.3"⟩, ⟨"38.413", "8.6.1.3"⟩, ⟨"38.413", "8.6.2.3"⟩, ⟨"38.413", "8.6.5.3"⟩, ⟨"38.413", "8.4.2.4"⟩, ⟨"38.413", "8.4.4.4"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ ["HANDOVER REQUEST", "PATH SWITCH REQUEST ACKNOWLEDGE", "INITIAL UE MESSAGE", "DOWNLINK NAS TRANSPORT", "REROUTE NAS REQUEST", "INITIAL CONTEXT SETUP REQUEST", "CONNECTION ESTABLISHMENT INDICATION", "UE INFORMATION TRANSFER"] ∧ x.partiallyAllowed ≠ [] ∧ (8 < x.allowed.length + x.partiallyAllowed.length ∨ ∃ s ∈ x.partiallyAllowed, s ∈ x.allowed)
  demands x := x.consideredFailed = true
  respected := ⟨downlinkNas, [slice1, slice2], [slice2], true⟩
  broken := ⟨downlinkNas, [slice1, slice2], [slice2], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contradictoryNssaiFails.watch : Watch contradictoryNssaiFails where
  read := observe fun m => match m.telling "considers failed" with
    | some (_, a) => let slices (s : SentMessage) (x : String) := (itemsIn s.message.ies x).filterMap (get · "S-NSSAI")
        ((m.was.sent a.detail).filter fun _ => [initialUe, downlinkNas, rerouteNas, contextSetup.request, establishment, informationTransfer, handoverRequest, pathSwitchAcknowledge].contains a.detail).toList.map fun s => ⟨a.detail, slices s "Allowed NSSAI", slices s "Partially Allowed NSSAI", a.yes⟩
    | none => []

/-! ## Mobility restrictions -/

/-- What an NG-RAN node knows of mobility restrictions after a DOWNLINK NAS TRANSPORT, an INITIAL CONTEXT SETUP REQUEST or a HANDOVER REQUEST. `received`: the message has the Mobility Restriction List IE. `stored`: the node had mobility restriction information. `unrestricted`: except for the PNI NPN mobility, it considers that no roaming and no access restriction apply to the UE. `particularArp`: one of the QoS flows includes the particular ARP value of TS 23.501.
From: 38.413 8.3.1.2, 38.413 8.4.2.2, 38.413 8.6.2.2 -/
structure RestrictionsKnown where
  message : String
  received : Bool
  stored : Bool
  particularArp : Bool
  unrestricted : Bool
deriving DecidableEq

/-- No restriction applies without the Mobility Restriction List IE, for a DOWNLINK NAS TRANSPORT if nothing is stored either; and, for an INITIAL CONTEXT SETUP REQUEST or a HANDOVER REQUEST, with the particular ARP value. -/
abbrev noListMeansNoRestriction : Rule RestrictionsKnown where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.6.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := (x.message = "DOWNLINK NAS TRANSPORT" ∧ x.received = false ∧ x.stored = false) ∨ (x.message ∈ ["INITIAL CONTEXT SETUP REQUEST", "HANDOVER REQUEST"] ∧ (x.received = false ∨ x.particularArp = true))
  demands x := x.unrestricted = true
  respected := ⟨downlinkNas, false, false, false, true⟩
  broken := ⟨downlinkNas, false, false, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noListMeansNoRestriction.watch : Watch noListMeansNoRestriction where
  read := observe fun m => match m.telling "considers the UE unrestricted", (m.telling "considers the UE unrestricted").bind fun (n, _) => m.was.lastTo n [downlinkNas, contextSetup.request, handoverRequest] with
    | some (_, a), some s => [⟨s.message.name, has s.message.ies "Mobility Restriction List", has m.was.kept "Mobility Restriction List", (m.was.act "has the particular ARP value").isSome, a.yes⟩]
    | _, _ => []

/-- Whether a DOWNLINK NAS TRANSPORT, an INITIAL CONTEXT SETUP REQUEST or a HANDOVER REQUEST contains the Allowed PNI-NPN List IE, and whether the node considers roaming or access to CAG cells as allowed for the UE.
From: 38.413 8.3.1.2, 38.413 8.4.2.2, 38.413 8.6.2.2 -/
structure CagAccess where
  allowedList : Bool
  allowed : Bool
deriving DecidableEq

abbrev cagOnlyWithAllowedList : Rule CagAccess where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.6.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.allowedList = false
  demands x := x.allowed = false
  respected := ⟨false, false⟩
  broken := ⟨false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- An IE with this name is somewhere inside, at most `depth` levels down. -/
def anywhere (name : String) : (depth : Nat) → List Ie → Bool
  | 0, _ => false
  | d + 1, l => l.any fun i => i.name == name || anywhere name d i.parts
def cagOnlyWithAllowedList.watch : Watch cagOnlyWithAllowedList where
  read := observe fun m => match m.telling "considers CAG cells allowed", (m.telling "considers CAG cells allowed").bind fun (n, _) => m.was.lastTo n [downlinkNas, contextSetup.request, handoverRequest] with
    | some (_, a), some s => [⟨anywhere "Allowed PNI-NPN List" 8 s.message.ies, a.yes⟩]
    | _, _ => []

/-! ## Non-delivery -/

/-- A NAS message received over a UE-associated logical NG-connection whose delivery the NG-RAN node decides not to start, or for which it cannot ensure that the UE received it. `reported`: the NAS-PDU IE of a NAS NON DELIVERY INDICATION sent for it, `none` if there is none although the node had the time.
From: 38.413 8.6.4.1, 38.413 8.6.4.2 -/
structure UndeliveredNas where
  nas : List UInt8
  reported : Option (List UInt8)
deriving DecidableEq

abbrev reportsNonDelivery : Rule UndeliveredNas where
  sources := [⟨"38.413", "8.6.4.1"⟩, ⟨"38.413", "8.6.4.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.reported = some x.nas
  respected := ⟨[1], some [1]⟩
  broken := ⟨[1], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsNonDelivery.watch : Watch reportsNonDelivery where
  read := observe fun m =>
    let open_ := m.was.told.filterMap fun (_, a) => if a.what == "does not deliver NAS" then octetsIn a.ies "NAS-PDU" else none
    match m.sending nonDelivery, m.telling "settled" with
      | some s, _ => (octetsIn s.message.ies "NAS-PDU").toList.filterMap fun o => if open_.contains o then some ⟨o, some o⟩ else none
      | none, some (n, _) => if (m.node n).isRan then open_.map (⟨·, none⟩) else []
      | none, none => []

/-- The NAS-PDU IE of a NAS NON DELIVERY INDICATION, and the NAS messages that the NG-RAN node received for the UE in a DOWNLINK NAS TRANSPORT or in a PDU SESSION RESOURCE SETUP REQUEST.
From: 38.413 9.2.5.4 -/
structure NonDeliveryReport where
  reported : List UInt8
  receivedBefore : List (List UInt8)
deriving DecidableEq

abbrev reportsOnlyReceivedNas : Rule NonDeliveryReport where
  sources := [⟨"38.413", "9.2.5.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.reported ∈ x.receivedBefore
  respected := ⟨[1], [[2], [1]]⟩
  broken := ⟨[1], [[2]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsOnlyReceivedNas.watch : Watch reportsOnlyReceivedNas where
  read := observe fun m => match m.sending nonDelivery with
    | some s => (octetsIn s.message.ies "NAS-PDU").toList.map fun o => ⟨o, (m.was.down.find? (· == o)).elim (m.was.down.take 3) fun x => [x]⟩
    | none => []

/-! ## Rerouting -/

/-- A REROUTE NAS REQUEST: the AMF Set ID in it, and that of the AMF to which the NG-RAN node sends the INITIAL UE MESSAGE again, `none` if it does not send it although it had the time.
From: 38.413 8.6.5.2 -/
structure Rerouting where
  supported : Bool
  amfSet : Nat
  sentToSet : Option Nat
deriving DecidableEq

abbrev reroutesToTheAmfSet : Rule Rerouting where
  sources := [⟨"38.413", "8.6.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true
  demands x := x.sentToSet = some x.amfSet
  respected := ⟨true, 9, some 9⟩
  broken := ⟨true, 9, some 8⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reroutesToTheAmfSet.watch : Watch reroutesToTheAmfSet where
  read := observe fun m => match m.was.reroute.bind fun r => (numberIn r.message.ies "AMF Set ID").map (r, ·) with
    | some (r, set) => match m.sending initialUe, m.telling "settled" with
      | some s, _ => (m.node s.target).set.toList.map fun k => ⟨m.supports s.source "AMF Set ID", set, some k⟩
      | none, some (n, _) => if r.target == n then [⟨m.supports n "AMF Set ID", set, none⟩] else []
      | none, none => []
    | none => []

/-- An IE of the INITIAL UE MESSAGE that a REROUTE NAS REQUEST contains, and the one of the same name in the rerouted message.
From: 38.413 8.6.5.2 -/
structure ReroutedIe where
  original : Ie
  rerouted : Option Ie
deriving DecidableEq

/-- What is rerouted is the INITIAL UE MESSAGE. The IEs that the request makes the node propagate, and the AMF Set ID IE, are apart. -/
abbrev reroutesTheSameMessage : Rule ReroutedIe where
  sources := [⟨"38.413", "8.6.5.1"⟩, ⟨"38.413", "8.6.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.original.name ∉ ["AMF Set ID", "Allowed NSSAI", "Partially Allowed NSSAI", "Source to Target AMF Information Reroute"]
  demands x := x.rerouted = some x.original
  respected := ⟨raw "NAS-PDU" [126, 0], some (raw "NAS-PDU" [126, 0])⟩
  broken := ⟨raw "NAS-PDU" [126, 0], some (raw "NAS-PDU" [126, 1])⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reroutesTheSameMessage.watch : Watch reroutesTheSameMessage where
  read := observe fun m => match m.sending initialUe, m.was.reroute with
    | some s, some r => (partsIn (partsIn r.message.ies "NGAP Message") initialUe).map fun i => ⟨i, get s.message.ies i.name⟩
    | _, _ => []

/-- An IE of a REROUTE NAS REQUEST, and the one of the same name in the rerouted INITIAL UE MESSAGE.
From: 38.413 8.6.5.2 -/
structure PropagatedIe where
  supported : Bool
  received : Ie
  rerouted : Option Ie
deriving DecidableEq

/-- The Allowed NSSAI and the Source to Target AMF Information Reroute are propagated; the Partially Allowed NSSAI too, if supported. -/
abbrev propagatesInReroutedMessage : Rule PropagatedIe where
  sources := [⟨"38.413", "8.6.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.received.name = "Allowed NSSAI" ∨ x.received.name = "Source to Target AMF Information Reroute" ∨ (x.received.name = "Partially Allowed NSSAI" ∧ x.supported = true)
  demands x := x.rerouted = some x.received
  respected := ⟨true, list "Allowed NSSAI" [[slice1]], some (list "Allowed NSSAI" [[slice1]])⟩
  broken := ⟨true, list "Partially Allowed NSSAI" [[slice1]], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def propagatesInReroutedMessage.watch : Watch propagatesInReroutedMessage where
  read := observe fun m => match m.sending initialUe, m.was.reroute with
    | some s, some r => r.message.ies.map fun i => ⟨m.supports s.source i.name, i, get s.message.ies i.name⟩
    | _, _ => []

/-- An INITIAL UE MESSAGE, with the AMF Set ID IE or not, and whether it is a rerouted one.
From: 38.413 8.6.1.2 -/
structure RerouteMark where
  amfSetId : Bool
  rerouted : Bool
deriving DecidableEq

/-- The AMF Set ID IE indicates that the message is a rerouted one: another does not have it. -/
abbrev amfSetIdOnlyWhenRerouted : Rule RerouteMark where
  sources := [⟨"38.413", "8.6.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.amfSetId = true
  demands x := x.rerouted = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfSetIdOnlyWhenRerouted.watch : Watch amfSetIdOnlyWhenRerouted where
  read := observe fun m => match m.sending initialUe with | some s => [⟨has s.message.ies "AMF Set ID", m.was.reroute.isSome⟩] | none => []

end FiveG.Ngap
