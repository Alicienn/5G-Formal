import FiveG.Pfcp.Association

/-! User plane data between the CP function and the UP function, End Marker packets, lawful interception, and the forwarding of data during handovers between 5GS and EPS (29.244 5.3, 5.7, 5.17).
What the CP function provisions is read in its requests; the packets themselves are told by the nodes. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## The rules that the CP function provisions -/

/-- The message sets up or modifies a PFCP session. -/
def isRequest (m : Message) : Bool := m.is .sessionEstablishmentRequest || m.is .sessionModificationRequest

/-- An Outer Header Creation: the first octet of its description, and the TEID with the IP address after it.
From: 29.244 5.3.3.2, 29.244 8.2.56 -/
structure HeaderCreated where
  description : Nat
  target : Octets
deriving DecidableEq
/-- It creates one GTP-U/UDP/IP header, over IPv4 (bit 1) or over IPv6 (bit 2). -/
def HeaderCreated.gtp (x : HeaderCreated) : Bool := x.description == 1 || x.description == 2
def readCreation (o : Octets) : HeaderCreated := let d := (o.getD 0 0).toNat; ⟨d, (o.drop 2).take (if d % 2 == 1 then 8 else 20)⟩

/-- A PDR that a CP function provisions, with its FAR. `source`: the Source Interface; `fteid`: it identifies a local F-TEID, given or to be chosen by the UP function; `qfis`: those of its PDI.
`removal`: the Outer Header Removal Description; `deletesContainer`: the PDU Session Container is deleted with it. `forwards`, `duplicates`: the FORW and DUPL flags. `destination`, `creation`: those of the Forwarding Parameters; `copyTo`, `copyCreation`: those of the Duplicating Parameters.
`measured`: it has a URR or a QER. `insertsQfis`: the QFIs in its QERs. `far`: its FAR ID.
From: 29.244 5.3.1, 29.244 5.3.3.2, 29.244 5.7.2, 29.244 5.17.3 -/
structure PdrSeen where
  source : Option Nat
  fteid : Bool := false
  qfis : List Nat := []
  removal : Option Nat := none
  deletesContainer : Bool := false
  far : Option Nat := none
  forwards : Bool := false
  duplicates : Bool := false
  destination : Option Nat := none
  creation : Option HeaderCreated := none
  copyTo : Option Nat := none
  copyCreation : Option HeaderCreated := none
  measured : Bool := false
  insertsQfis : List Nat := []
deriving DecidableEq
def ruleWith (rules : List SessionRule) (kind id : Nat) : Option SessionRule := rules.find? fun r => r.kind == kind && r.id == id
/-- The elements of a PDI, with those of the Traffic Endpoint that it names. -/
def detection (rules : List SessionRule) (pdr : SessionRule) : Elements :=
  let l := elementsOf ((pdr.elements.first 2).getD [])
  l ++ (l.contents 131).flatMap fun o => ((ruleWith rules 127 (number o)).map (·.elements)).getD []
def lowBits (o : Octets) : Nat := (o.getD 0 0).toNat % 16
def pdrSeen (rules : List SessionRule) (pdr : SessionRule) : PdrSeen :=
  let l := pdr.elements; let pdi := detection rules pdr
  let far := (l.first 108).bind fun o => ruleWith rules 3 (number o)
  let part (t : Nat) := far.map fun f => elementsOf ((f.elements.first t).getD [])
  let action (b : Nat) := far.any fun f => (f.elements.first 44).any fun o => bitOf o 1 b
  let qers := (l.contents 109).filterMap fun o => ruleWith rules 7 (number o)
  { source := (pdi.first 20).map lowBits, fteid := (pdi.first 21).isSome, qfis := (pdi.contents 124).map number
    removal := (l.first 95).map fun o => (o.getD 0 0).toNat, deletesContainer := (l.first 95).any fun o => bitOf o 2 1
    far := (l.first 108).map number, forwards := action 2, duplicates := action 5
    destination := (part 4).bind fun p => (p.first 42).map lowBits, creation := (part 4).bind fun p => (p.first 84).map readCreation
    copyTo := (part 5).bind fun p => (p.first 42).map lowBits, copyCreation := (part 5).bind fun p => (p.first 84).map readCreation
    measured := !(l.contents 81 ++ l.contents 109).isEmpty, insertsQfis := qers.flatMap fun q => (q.elements.contents 124).map number }

/-- What a CP function wants with some PDRs, and how it provisions them.
From: 29.244 5.3.1, 29.244 5.7.2, 29.244 5.17.3 -/
structure ProvisionSeen where
  what : Provision
  pdrs : List PdrSeen
deriving DecidableEq
def provisionsSeen (s : PfcpStep) : List ProvisionSeen := match s.happens with
  | .acts n (.provisionsFor x ids) => match (s.before.node n).lastSent.bind s.before.contentAsked with
    | some c => [⟨x, ids.filterMap fun id => (ruleWith c.rules 1 id).map (pdrSeen c.rules)⟩]
    | none => []
  | _ => []
/-- 0 for GTP-U/UDP/IPv4, 1 for GTP-U/UDP/IPv6. -/
def removesGtp (x : Provision) (p : PdrSeen) : Prop := p.removal = some (if x.ipv6 then 1 else 0)
instance (x : Provision) (p : PdrSeen) : Decidable (removesGtp x p) := inferInstanceAs (Decidable (_ = _))
def toCpFunction : List RuleUse := [.uePackets, .pdnPackets, .toBuffer, .ciotData]
def fromCpFunction : List RuleUse := [.uePacketsBack, .pdnPacketsBack, .bufferedBack, .ciotDataBack, .endMarkers]

/-- To have packets of the UE, of the external network, to be buffered, or of the Control Plane CIoT optimisation forwarded to it, the CP function provisions PDRs whose FAR forwards to the CP function side, with an Outer Header Creation for GTP-U/UDP/IPv4 or IPv6 and the F-TEID assigned in the CP function. This F-TEID is of this PFCP session and PDR alone, unless one tunnel serves the UP function or the external network. -/
abbrev farTowardsTheCpFunction : Rule ProvisionSeen where
  sources := [⟨"29.244", "5.3.1"⟩, ⟨"29.244", "5.3.3.2"⟩, ⟨"29.244", "5.3.4.2"⟩, ⟨"29.244", "5.3.5.2"⟩, ⟨"29.244", "5.13.2"⟩, ⟨"23.501", "5.8.2.5.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.what.use ∈ toCpFunction
  demands x := x.pdrs ≠ [] ∧ (x.what.sharedTunnel = true ∨ x.what.reused = false) ∧ ∀ p ∈ x.pdrs, p.forwards = true ∧ p.destination = some 3 ∧ (∃ c ∈ p.creation, c.gtp = true ∧ c.target = x.what.target)
  respected := ⟨{ use := .toBuffer, target := [0, 0, 0, 5, 10, 0, 0, 1] }, [{ source := some 1, fteid := true, removal := some 0, far := some 1, forwards := true, destination := some 3, creation := some ⟨1, [0, 0, 0, 5, 10, 0, 0, 1]⟩ }]⟩
  broken := ⟨{ use := .toBuffer, target := [0, 0, 0, 5, 10, 0, 0, 1] }, [{ source := some 1, fteid := true, removal := some 0, far := some 1, forwards := true, destination := some 0, creation := some ⟨1, [0, 0, 0, 5, 10, 0, 0, 1]⟩ }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farTowardsTheCpFunction.watch : Watch farTowardsTheCpFunction where read := observe provisionsSeen

/--  -/
abbrev headerRemovalTowardsTheCpFunction : Rule ProvisionSeen where
  sources := [⟨"29.244", "5.3.3.2"⟩, ⟨"29.244", "5.3.4.2"⟩, ⟨"29.244", "5.3.5.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.what.inGtp = true ∧ (x.what.use ∈ [.toBuffer, .ciotData] ∨ x.what.use = .uePackets ∧ x.what.sharedTunnel = true)
  demands x := ∀ p ∈ x.pdrs, if x.what.use = .uePackets ∧ x.what.wholePacket = true then p.removal = none else removesGtp x.what p
  respected := ⟨{ use := .toBuffer, target := [0, 0, 0, 5, 10, 0, 0, 1] }, [{ source := some 1, fteid := true, removal := some 0, far := some 1, forwards := true, destination := some 3, creation := some ⟨1, [0, 0, 0, 5, 10, 0, 0, 1]⟩ }]⟩
  broken := ⟨{ use := .uePackets, sharedTunnel := true, wholePacket := true, target := [0, 0, 0, 5, 10, 0, 0, 1] }, [{ source := some 0, fteid := true, removal := some 0, far := some 1, forwards := true, destination := some 3, creation := some ⟨1, [0, 0, 0, 5, 10, 0, 0, 1]⟩ }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerRemovalTowardsTheCpFunction.watch : Watch headerRemovalTowardsTheCpFunction where read := observe provisionsSeen

/-- The PDI of such a PDR identifies the traffic to forward: packets of the UE come from the uplink direction, that is from the Access side; packets of the external network, those to be buffered and those of the Control Plane CIoT optimisation come from the downlink direction. -/
abbrev pdrTowardsTheCpFunctionMatchesItsDirection : Rule ProvisionSeen where
  sources := [⟨"29.244", "5.3.1"⟩, ⟨"29.244", "5.3.3.2"⟩, ⟨"29.244", "5.3.4.2"⟩, ⟨"29.244", "5.3.5.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.what.use ∈ toCpFunction
  demands x := ∀ p ∈ x.pdrs, if x.what.use = .uePackets then p.source = some 0 else p.source.isSome = true ∧ p.source ≠ some 0 ∧ p.source ≠ some 3
  respected := ⟨{ use := .toBuffer, target := [0, 0, 0, 5, 10, 0, 0, 1] }, [{ source := some 1, fteid := true, removal := some 0, far := some 1, forwards := true, destination := some 3, creation := some ⟨1, [0, 0, 0, 5, 10, 0, 0, 1]⟩ }]⟩
  broken := ⟨{ use := .toBuffer, target := [0, 0, 0, 5, 10, 0, 0, 1] }, [{ source := some 0, fteid := true, removal := some 0, far := some 1, forwards := true, destination := some 3, creation := some ⟨1, [0, 0, 0, 5, 10, 0, 0, 1]⟩ }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrTowardsTheCpFunctionMatchesItsDirection.watch : Watch pdrTowardsTheCpFunctionMatchesItsDirection where read := observe provisionsSeen

/-- To send packets to the UP function, the CP function provisions PDRs whose Source Interface is the CP function side, which identify an F-TEID assigned in the UP function for this PDR alone, and which remove the GTP-U/UDP/IPv4 or IPv6 header of the tunnel, with a FAR that forwards the packets. -/
abbrev pdrFromTheCpFunction : Rule ProvisionSeen where
  sources := [⟨"29.244", "5.3.1"⟩, ⟨"29.244", "5.3.2"⟩, ⟨"29.244", "5.3.3.3"⟩, ⟨"29.244", "5.3.4.3"⟩, ⟨"29.244", "5.3.5.3"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.what.use ∈ fromCpFunction
  demands x := x.pdrs ≠ [] ∧ x.what.reused = false ∧ ∀ p ∈ x.pdrs, p.source = some 3 ∧ p.fteid = true ∧ removesGtp x.what p ∧ p.forwards = true
  respected := ⟨{ use := .bufferedBack }, [{ source := some 3, fteid := true, removal := some 0, far := some 2, forwards := true, destination := some 0, creation := some ⟨1, [0, 0, 0, 6, 10, 0, 0, 8]⟩, measured := true }]⟩
  broken := ⟨{ use := .bufferedBack }, [{ source := some 3, fteid := true, far := some 2, forwards := true, destination := some 0, creation := some ⟨1, [0, 0, 0, 6, 10, 0, 0, 8]⟩ }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrFromTheCpFunction.watch : Watch pdrFromTheCpFunction where read := observe provisionsSeen

/-- URRs and QERs may also be configured for the data that the CP function sends to the UP function. -/
abbrev fromTheCpFunctionMayBeMeasured : Rule ProvisionSeen where
  sources := [⟨"29.244", "5.3.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.what.use ∈ fromCpFunction
  demands x := ∃ p ∈ x.pdrs, p.measured = true
  respected := ⟨{ use := .bufferedBack }, [{ source := some 3, fteid := true, removal := some 0, far := some 2, forwards := true, destination := some 0, creation := some ⟨1, [0, 0, 0, 6, 10, 0, 0, 8]⟩, measured := true }]⟩
  broken := ⟨{ use := .bufferedBack }, [{ source := some 3, fteid := true, removal := some 0, far := some 2, forwards := true, destination := some 0, creation := some ⟨1, [0, 0, 0, 6, 10, 0, 0, 8]⟩ }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fromTheCpFunctionMayBeMeasured.watch : Watch fromTheCpFunctionMayBeMeasured where read := observe provisionsSeen

/-- The downlink data that was buffered in the CP function goes from the UP function towards the RAN: the FAR forwards it to the Access side, with an Outer Header Creation for GTP-U/UDP/IPv4 or IPv6. -/
abbrev farTowardsTheRan : Rule ProvisionSeen where
  sources := [⟨"29.244", "5.3.3.3"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.what.use = .bufferedBack
  demands x := ∀ p ∈ x.pdrs, p.destination = some 0 ∧ ∃ c ∈ p.creation, c.gtp = true
  respected := ⟨{ use := .bufferedBack }, [{ source := some 3, fteid := true, removal := some 0, far := some 2, forwards := true, destination := some 0, creation := some ⟨1, [0, 0, 0, 6, 10, 0, 0, 8]⟩, measured := true }]⟩
  broken := ⟨{ use := .bufferedBack }, [{ source := some 3, fteid := true, removal := some 0, far := some 2, forwards := true, destination := some 0 }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farTowardsTheRan.watch : Watch farTowardsTheRan where read := observe provisionsSeen

/-- For the End Marker packets that the CP function constructs, the UP function is provisioned to decapsulate GTP-U once and to forward the resulting packets without any further change: nothing is added to them. -/
abbrev endMarkersAreForwardedUnchanged : Rule ProvisionSeen where
  sources := [⟨"29.244", "5.3.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.what.use = .endMarkers
  demands x := ∀ p ∈ x.pdrs, p.creation = none
  respected := ⟨{ use := .endMarkers }, [{ source := some 3, fteid := true, removal := some 0, far := some 2, forwards := true, destination := some 0, measured := true }]⟩
  broken := ⟨{ use := .endMarkers }, [{ source := some 3, fteid := true, removal := some 0, far := some 2, forwards := true, destination := some 0, creation := some ⟨1, [0, 0, 0, 6, 10, 0, 0, 8]⟩ }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endMarkersAreForwardedUnchanged.watch : Watch endMarkersAreForwardedUnchanged where read := observe provisionsSeen

/-- For lawful interception in EPC, the FAR of the PDRs of the traffic to intercept has the DUPL flag and Duplicating Parameters with the Destination Interface "LI Function" and an Outer Header Creation for GTP-U to an F-TEID that the SX3LIF, or the LMISF, assigned for this traffic alone. -/
abbrev interceptedTrafficIsDuplicated : Rule ProvisionSeen where
  sources := [⟨"29.244", "5.7.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.what.use = .interception
  demands x := x.pdrs ≠ [] ∧ x.what.reused = false ∧ ∀ p ∈ x.pdrs, p.duplicates = true ∧ p.copyTo = some 4 ∧ (∃ c ∈ p.copyCreation, c.gtp = true ∧ c.target = x.what.target)
  respected := ⟨{ use := .interception, target := [0, 0, 0, 7, 10, 0, 0, 20] }, [{ source := some 0, forwards := true, duplicates := true, copyTo := some 4, copyCreation := some ⟨1, [0, 0, 0, 7, 10, 0, 0, 20]⟩ }]⟩
  broken := ⟨{ use := .interception, target := [0, 0, 0, 7, 10, 0, 0, 20] }, [{ source := some 0, forwards := true, copyTo := some 4, copyCreation := some ⟨1, [0, 0, 0, 7, 10, 0, 0, 20]⟩ }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interceptedTrafficIsDuplicated.watch : Watch interceptedTrafficIsDuplicated where read := observe provisionsSeen

/-- To forward data during a handover from 5GS to EPS, the SMF provisions for an E-RAB one PDR, which has the QFIs mapped to the E-RAB, deletes the PDU Session Container with the outer header, and has a FAR that forwards to the F-TEID of the SGW for this E-RAB. -/
abbrev forwardingToEps : Rule ProvisionSeen where
  sources := [⟨"29.244", "5.17.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.what.use = .toEps
  demands x := x.pdrs.length = 1 ∧ ∀ p ∈ x.pdrs, (∀ q ∈ x.what.qfis, q ∈ p.qfis) ∧ (∀ q ∈ p.qfis, q ∈ x.what.qfis) ∧ p.deletesContainer = true ∧ p.forwards = true ∧ p.creation.map (·.target) = some x.what.target
  respected := ⟨{ use := .toEps, target := [0, 0, 0, 3, 10, 0, 0, 30], qfis := [1, 2] }, [{ source := some 0, fteid := true, qfis := [1, 2], removal := some 0, deletesContainer := true, far := some 3, forwards := true, creation := some ⟨1, [0, 0, 0, 3, 10, 0, 0, 30]⟩ }]⟩
  broken := ⟨{ use := .toEps, target := [0, 0, 0, 3, 10, 0, 0, 30], qfis := [1, 2] }, [{ source := some 0, fteid := true, qfis := [1, 2], removal := some 0, far := some 3, forwards := true, creation := some ⟨1, [0, 0, 0, 3, 10, 0, 0, 30]⟩ }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingToEps.watch : Watch forwardingToEps where read := observe provisionsSeen

/-- To forward data during a handover from EPS to 5GS, the SMF provisions for an E-RAB one PDR, with one QER that has the QFI of one of the QoS flows mapped to the E-RAB, and with a FAR that forwards to the F-TEID of the target NG-RAN for the tunnel of the PDU session. -/
abbrev forwardingFromEps : Rule ProvisionSeen where
  sources := [⟨"29.244", "5.17.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.what.use = .fromEps
  demands x := x.pdrs.length = 1 ∧ ∀ p ∈ x.pdrs, p.insertsQfis.length = 1 ∧ (∀ q ∈ p.insertsQfis, q ∈ x.what.qfis) ∧ p.forwards = true ∧ p.creation.map (·.target) = some x.what.target
  respected := ⟨{ use := .fromEps, target := [0, 0, 0, 4, 10, 0, 0, 40], qfis := [1, 2] }, [{ source := some 1, fteid := true, removal := some 0, far := some 4, forwards := true, creation := some ⟨1, [0, 0, 0, 4, 10, 0, 0, 40]⟩, measured := true, insertsQfis := [2] }]⟩
  broken := ⟨{ use := .fromEps, target := [0, 0, 0, 4, 10, 0, 0, 40], qfis := [1, 2] }, [{ source := some 1, fteid := true, removal := some 0, far := some 4, forwards := true, creation := some ⟨1, [0, 0, 0, 4, 10, 0, 0, 40]⟩, measured := true, insertsQfis := [5] }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingFromEps.watch : Watch forwardingFromEps where read := observe provisionsSeen

/-- A request that creates or updates FARs. `fiveG`: it goes over N4 or N4mb, so in 5GC. `toInterception`: a FAR has Duplicating Parameters with the Destination Interface "LI Function".
From: 29.244 5.7.1, 29.244 5.7.3 -/
structure InterceptionAsked where
  fiveG : Bool
  toInterception : Bool
deriving DecidableEq
def interceptionsAsked (s : PfcpStep) : List InterceptionAsked := match s.happens with
  | .passes m _ => if !m.message.sessionRelated || m.message.responseKind.isNone then [] else
    let l := m.message.all; let fars := l.contents 3 ++ l.contents 10
    let on := s.before.interfaces m.source m.target
    if fars.isEmpty || on.isEmpty then [] else
      [⟨on.all fun i => i == .n4 || i == .n4mb, fars.any fun o => (elementsOf o).any fun e => (e.1 == 5 || e.1 == 105) && ((elementsOf e.2).first 42).any (lowBits · == 4)⟩]
  | _ => []

/-- PFCP is not used for lawful interception in 5GC, only in EPC: over N4, no FAR duplicates packets to the LI Function. -/
abbrev noInterceptionByPfcpIn5gc : Rule InterceptionAsked where
  sources := [⟨"29.244", "5.7.1"⟩, ⟨"29.244", "5.7.3"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.fiveG = true
  demands x := x.toInterception = false
  respected := ⟨true, false⟩
  broken := ⟨true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noInterceptionByPfcpIn5gc.watch : Watch noInterceptionByPfcpIn5gc where read := observe interceptionsAsked

/-- The FARs of the PDRs that forward data from EPS to 5GS in one PFCP session, that is for one PDU session: the F-TEID of the data forwarding tunnel, and the FAR ID, for each E-RAB.
From: 29.244 5.17.3 -/
structure ForwardingFars where
  fars : List (HeaderCreated × Nat)
deriving DecidableEq
def forwardingFars (s : PfcpStep) : List ForwardingFars := match s.happens with
  | .acts n (.provisionsFor x _) => if x.use != .fromEps then [] else match (s.before.node n).lastSent.bind s.before.contentAsked with
    | some c => [⟨((c.rules.filter (·.kind == 1)).map (pdrSeen c.rules)).filterMap fun p => match p.creation, p.far, p.insertsQfis with | some h, some f, _ :: _ => if p.forwards && h.target == x.target then some (h, f) else none | _, _, _ => none⟩]
    | none => []
  | _ => []

/-- During a handover from EPS to 5GS, there is one FAR for each data forwarding tunnel, that is for each PDU session: the PDRs of all its E-RABs have the same. -/
abbrev oneFarForEachForwardingTunnel : Rule ForwardingFars where
  sources := [⟨"29.244", "5.17.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.fars ≠ []
  demands x := ∀ a ∈ x.fars, ∀ b ∈ x.fars, a.1 = b.1 → a.2 = b.2
  respected := ⟨[(⟨1, [0, 0, 0, 4, 10, 0, 0, 40]⟩, 4), (⟨1, [0, 0, 0, 4, 10, 0, 0, 40]⟩, 4)]⟩
  broken := ⟨[(⟨1, [0, 0, 0, 4, 10, 0, 0, 40]⟩, 4), (⟨1, [0, 0, 0, 4, 10, 0, 0, 40]⟩, 5)]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneFarForEachForwardingTunnel.watch : Watch oneFarForEachForwardingTunnel where read := observe forwardingFars

/-! ## Tunnels -/

def tunnelsSet (s : PfcpStep) : List TunnelSet := match s.happens with
  | .acts _ (.setsTunnel x) => [x]
  | _ => []

/-- For the packets subject to buffering in the CP function, there is one tunnel for each bearer of a PDN connection in EPC, and for each PDU session in 5GC; for the Control Plane CIoT 5GS Optimisation, one for each PDU session. -/
abbrev oneTunnelPerBearerOrSession : Rule TunnelSet where
  sources := [⟨"29.244", "5.3.3.1"⟩, ⟨"29.244", "5.3.5.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.scenario = 3 ∨ x.scenario = 5 ∧ x.epc = false
  demands x := x.per = if x.epc = true then .bearer else .pduSession
  respected := ⟨true, 3, .bearer⟩
  broken := ⟨false, 3, .upFunction⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneTunnelPerBearerOrSession.watch : Watch oneTunnelPerBearerOrSession where read := observe tunnelsSet

/-- The CP function may set up one tunnel for each bearer of a PDN connection in EPC, for example for scenarios 1 and 3, and for each PDU session in 5GC, for example for scenarios 1, 3 and 5; or one for each UP function or external network, for example for scenarios 1, 2 and 4. -/
abbrev tunnelsMayBePer : Rule TunnelSet where
  sources := [⟨"29.244", "5.3.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.scenario ∈ (if x.epc = true then [1, 2, 3, 4] else [1, 2, 3, 4, 5])
  demands x := x.per = .bearer ∧ x.epc = true ∧ x.scenario ∈ [1, 3] ∨ x.per = .pduSession ∧ x.epc = false ∧ x.scenario ∈ [1, 3, 5] ∨ x.per ∈ [.upFunction, .dataNetwork] ∧ x.scenario ∈ [1, 2, 4]
  respected := ⟨true, 3, .bearer⟩
  broken := ⟨true, 2, .bearer⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelsMayBePer.watch : Watch tunnelsMayBePer where read := observe tunnelsSet

/-! ## The packets -/

def packetsForwarded (s : PfcpStep) : List ForwardedPacket := match s.happens with
  | .acts _ (.forwards x) => [x]
  | _ => []

/-- User plane data may be forwarded between the two functions in the scenarios of Table 5.3.1-1: packets between the UE and the CP function (1), packets between the CP function and the external network (2), packets subject to buffering in the CP function (3), End Marker packets that the CP function constructs, only towards the UP function (4), and, in 5GC only, data of the Control Plane CIoT 5GS Optimisation (5). -/
abbrev dataMayBeForwarded : Rule ForwardedPacket where
  sources := [⟨"29.244", "5.3.1"⟩, ⟨"23.501", "5.8.2.5.2"⟩]
  strength := .may
  actors := ["CP function", "UP function", "SMF", "UPF"]
  applies x := x.leg ∈ [.upToCp, .cpToUp]
  demands x := x.scenario ∈ [1, 2, 3] ∨ x.scenario = 4 ∧ x.leg = .cpToUp ∨ x.scenario = 5 ∧ x.epc = false
  respected := { leg := .upToCp, scenario := 3, fteid := [0, 0, 0, 5, 10, 0, 0, 1], assigned := [0, 0, 0, 5, 10, 0, 0, 1], toKeep := [192], extensions := [192] }
  broken := { leg := .upToCp, scenario := 4, fteid := [0, 0, 0, 5, 10, 0, 0, 1], assigned := [0, 0, 0, 5, 10, 0, 0, 1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataMayBeForwarded.watch : Watch dataMayBeForwarded where read := observe packetsForwarded

/-- User plane packets between the CP function and the UP function, and those that go to the SX3LIF or LMISF for lawful interception, are encapsulated in GTP-U, with the IP address and TEID that the receiver assigned for this tunnel. -/
abbrev dataTravelsInGtp : Rule ForwardedPacket where
  sources := [⟨"29.244", "5.3.1"⟩, ⟨"29.244", "5.3.3.2"⟩, ⟨"29.244", "5.3.3.3"⟩, ⟨"29.244", "5.3.4.2"⟩, ⟨"29.244", "5.3.4.3"⟩, ⟨"29.244", "5.3.5.2"⟩, ⟨"29.244", "5.3.5.3"⟩, ⟨"29.244", "5.7.2"⟩]
  strength := .must
  actors := ["CP function", "UP function", "SMF", "UPF"]
  applies x := x.leg ∈ [.upToCp, .cpToUp, .upToInterception]
  demands x := x.encapsulated = true ∧ x.fteid = x.assigned
  respected := { leg := .upToCp, scenario := 3, fteid := [0, 0, 0, 5, 10, 0, 0, 1], assigned := [0, 0, 0, 5, 10, 0, 0, 1], toKeep := [192], extensions := [192] }
  broken := { leg := .upToCp, scenario := 3, fteid := [0, 0, 0, 9, 10, 0, 0, 9], assigned := [0, 0, 0, 5, 10, 0, 0, 1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataTravelsInGtp.watch : Watch dataTravelsInGtp where read := observe packetsForwarded

/-- Packets subject to buffering in the CP function, and those of the Control Plane CIoT 5GS Optimisation, travel as G-PDUs: a T-PDU behind the GTP-U header of this tunnel, whether they were received as T-PDUs or as G-PDUs. -/
abbrev onlyTheTunnelHeaderIsAdded : Rule ForwardedPacket where
  sources := [⟨"29.244", "5.3.3.2"⟩, ⟨"29.244", "5.3.3.3"⟩, ⟨"29.244", "5.3.5.2"⟩, ⟨"29.244", "5.3.5.3"⟩]
  strength := .must
  actors := ["CP function", "UP function", "SMF", "UPF"]
  applies x := x.leg ∈ [.upToCp, .cpToUp] ∧ x.scenario ∈ [3, 5]
  demands x := x.gPdu = false
  respected := { leg := .upToCp, scenario := 3, fteid := [0, 0, 0, 5, 10, 0, 0, 1], assigned := [0, 0, 0, 5, 10, 0, 0, 1], toKeep := [192], extensions := [192] }
  broken := { leg := .upToCp, scenario := 3, fteid := [0, 0, 0, 5, 10, 0, 0, 1], assigned := [0, 0, 0, 5, 10, 0, 0, 1], gPdu := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTheTunnelHeaderIsAdded.watch : Watch onlyTheTunnelHeaderIsAdded where read := observe packetsForwarded

/-- Between the two functions, the G-PDUs keep the GTP-U extension headers: from the UP function, for packets to be buffered and for the Control Plane CIoT 5GS Optimisation, those that it received with them and those that a QER made it create; from the CP function, for the packets that were buffered, those that it had received from the UP function; and from the UP function towards the RAN, those that it received from the CP function. -/
abbrev extensionHeadersAreKept : Rule ForwardedPacket where
  sources := [⟨"29.244", "5.3.3.2"⟩, ⟨"29.244", "5.3.3.3"⟩, ⟨"29.244", "5.3.5.2"⟩]
  strength := .must
  actors := ["CP function", "UP function", "SMF", "UPF"]
  applies x := x.leg = .upToCp ∧ x.scenario ∈ [3, 5] ∨ x.leg ∈ [.cpToUp, .upToRan] ∧ x.scenario = 3
  demands x := ∀ h ∈ x.toKeep, h ∈ x.extensions
  respected := { leg := .upToCp, scenario := 3, fteid := [0, 0, 0, 5, 10, 0, 0, 1], assigned := [0, 0, 0, 5, 10, 0, 0, 1], toKeep := [192], extensions := [192] }
  broken := { leg := .upToCp, scenario := 3, fteid := [0, 0, 0, 5, 10, 0, 0, 1], assigned := [0, 0, 0, 5, 10, 0, 0, 1], toKeep := [192] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extensionHeadersAreKept.watch : Watch extensionHeadersAreKept where read := observe packetsForwarded

/-- Over a tunnel for a whole UP function or external network, the CP function sends T-PDUs for the traffic towards SGi or N6; for data to be sent over a bearer, it sends G-PDUs whose inner GTP-U header has the F-TEID that the downstream GTP-U peer assigned to this bearer. -/
abbrev whatTheSharedTunnelCarries : Rule ForwardedPacket where
  sources := [⟨"29.244", "5.3.4.3"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.leg = .cpToUp ∧ x.sharedTunnel = true ∧ x.scenario ∈ [1, 2]
  demands x := if x.towardsNetwork = true then x.gPdu = false else x.gPdu = true ∧ x.innerFteid = x.bearerFteid
  respected := { leg := .cpToUp, scenario := 1, sharedTunnel := true, fteid := [0, 0, 0, 6, 10, 0, 0, 2], assigned := [0, 0, 0, 6, 10, 0, 0, 2], gPdu := true, innerFteid := [0, 0, 0, 8, 10, 0, 0, 8], bearerFteid := [0, 0, 0, 8, 10, 0, 0, 8] }
  broken := { leg := .cpToUp, scenario := 1, sharedTunnel := true, fteid := [0, 0, 0, 6, 10, 0, 0, 2], assigned := [0, 0, 0, 6, 10, 0, 0, 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def whatTheSharedTunnelCarries.watch : Watch whatTheSharedTunnelCarries where read := observe packetsForwarded

def identifications (s : PfcpStep) : List FteidIdentification := match s.happens with
  | .acts _ (.identifies x) => [x]
  | _ => []

/-- The F-TEID in the header of the encapsulating GTP-U packet tells the CP function to which PDN connection and bearer the data belongs, and tells the SX3LIF or LMISF which traffic is intercepted. In EPC, the remote F-TEID in an Error Indication Report tells the CP function for which bearer it came. -/
abbrev fteidIdentifies : Rule FteidIdentification where
  sources := [⟨"29.244", "5.3.1"⟩, ⟨"29.244", "5.7.2"⟩, ⟨"29.244", "5.10"⟩]
  strength := .must
  actors := ["CP function", "SX3LIF", "LMISF"]
  applies _ := True
  demands x := x.used = x.given
  respected := ⟨.forwardedData, [0, 0, 0, 5, 10, 0, 0, 1], [0, 0, 0, 5, 10, 0, 0, 1]⟩
  broken := ⟨.forwardedData, [0, 0, 0, 5, 10, 0, 0, 1], [0, 0, 0, 6, 10, 0, 0, 1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fteidIdentifies.watch : Watch fteidIdentifies where read := observe identifications

/-! ## End Marker packets -/

/-- Which function constructs the End Marker packets. `configured`: the one that the configuration of the network says.
From: 29.244 5.3.2 -/
structure EndMarkerBuilder where
  configured : Side
  builder : Side
deriving DecidableEq
def endMarkerBuilders (s : PfcpStep) : List EndMarkerBuilder := match s.happens with
  | .acts _ (.endMarkersBuiltBy c b) => [⟨c, b⟩]
  | _ => []

/-- End Marker packets are constructed either in the CP function or in the UP function, as the configuration of the network says. -/
abbrev endMarkersAreBuiltWhereConfigured : Rule EndMarkerBuilder where
  sources := [⟨"29.244", "5.3.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.builder = x.configured
  respected := ⟨.up, .up⟩
  broken := ⟨.up, .cp⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endMarkersAreBuiltWhereConfigured.watch : Watch endMarkersAreBuiltWhereConfigured where read := observe endMarkerBuilders

/--  -/
abbrev upShouldBuildEndMarkers : Rule EndMarkerBuilder where
  sources := [⟨"29.244", "5.3.2"⟩]
  strength := .should
  actors := ["CP function"]
  applies _ := True
  demands x := x.builder = .up
  respected := ⟨.up, .up⟩
  broken := ⟨.cp, .cp⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upShouldBuildEndMarkers.watch : Watch upShouldBuildEndMarkers where read := observe endMarkerBuilders

/-- The FARs in the PFCP Session Modification Request by which a CP function asks for End Marker packets. For each: it has a new downstream F-TEID, in the Outer Header Creation of the Update Forwarding Parameters; the SNDEM flag is 1.
From: 29.244 5.3.2 -/
structure EndMarkersAsked where
  modification : Bool
  fars : List (Bool × Bool)
deriving DecidableEq
def endMarkersAsked (s : PfcpStep) : List EndMarkersAsked := match s.happens with
  | .acts n (.sentFor .requestEndMarkers) => match (s.before.node n).lastSent with
    | some m => [⟨m.message.is .sessionModificationRequest, (m.message.all.contents 10).map fun o => let p := elementsOf (((elementsOf o).first 11).getD []); ((p.first 84).any fun c => (readCreation c).gtp, p.bit 49 2)⟩]
    | none => []
  | _ => []

/-- To make the UP function construct and send End Marker packets, the CP function sends a PFCP Session Modification Request that has one or more FARs with the new downstream F-TEID and with the SNDEM flag. -/
abbrev endMarkersAreAskedWithTheNewFteid : Rule EndMarkersAsked where
  sources := [⟨"29.244", "5.3.2"⟩, ⟨"29.244", "7.5.4.3"⟩, ⟨"23.501", "5.8.2.9.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.modification = true ∧ (true, true) ∈ x.fars
  respected := ⟨true, [(true, true)]⟩
  broken := ⟨true, [(true, false)]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endMarkersAreAskedWithTheNewFteid.watch : Watch endMarkersAreAskedWithTheNewFteid where read := observe endMarkersAsked

/-- A PFCP session that a CP function establishes to forward End Marker packets.
From: 29.244 5.3.2 -/
structure MarkerSession where
  existing : Bool
  tied : Bool
deriving DecidableEq
def markerSessions (s : PfcpStep) : List MarkerSession := match s.happens with
  | .acts _ (.setsMarkerSession e t) => [⟨e, t⟩]
  | _ => []

/--  -/
abbrev oneStandaloneSessionForEndMarkers : Rule MarkerSession where
  sources := [⟨"29.244", "5.3.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.existing = false ∧ x.tied = false
  respected := ⟨false, false⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneStandaloneSessionForEndMarkers.watch : Watch oneStandaloneSessionForEndMarkers where read := observe markerSessions

def endMarkersSent (s : PfcpStep) : List BuiltEndMarker := match s.happens with
  | .acts _ (.sendsEndMarker x) => [x]
  | _ => []

/-- An End Marker packet that the CP function constructs has the destination IP address and the TEID of the old F-TEID, and as source the IP address of the F-TEID of the UP function. -/
abbrev endMarkerHasTheOldFteid : Rule BuiltEndMarker where
  sources := [⟨"29.244", "5.3.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.destination = x.oldFteid ∧ x.source = x.upAddress
  respected := ⟨[0, 0, 0, 1, 10, 0, 0, 8], [0, 0, 0, 1, 10, 0, 0, 8], [10, 0, 0, 2], [10, 0, 0, 2], true, [0, 0, 0, 6, 10, 0, 0, 2], [0, 0, 0, 6, 10, 0, 0, 2], true⟩
  broken := ⟨[0, 0, 0, 2, 10, 0, 0, 9], [0, 0, 0, 1, 10, 0, 0, 8], [10, 0, 0, 2], [10, 0, 0, 2], true, [0, 0, 0, 6, 10, 0, 0, 2], [0, 0, 0, 6, 10, 0, 0, 2], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endMarkerHasTheOldFteid.watch : Watch endMarkerHasTheOldFteid where read := observe endMarkersSent

/-- The CP function sends its End Marker packets encapsulated in GTP-U to the F-TEID assigned in the UP function for the PFCP session that forwards them, and only after the PFCP Session Modification Response which says that the UP function has switched to a new F-TEID. -/
abbrev endMarkerGoesAfterTheSwitch : Rule BuiltEndMarker where
  sources := [⟨"29.244", "5.3.2"⟩, ⟨"23.501", "5.8.2.9.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.encapsulated = true ∧ x.sentTo = x.assigned ∧ x.afterSwitch = true
  respected := ⟨[0, 0, 0, 1, 10, 0, 0, 8], [0, 0, 0, 1, 10, 0, 0, 8], [10, 0, 0, 2], [10, 0, 0, 2], true, [0, 0, 0, 6, 10, 0, 0, 2], [0, 0, 0, 6, 10, 0, 0, 2], true⟩
  broken := ⟨[0, 0, 0, 1, 10, 0, 0, 8], [0, 0, 0, 1, 10, 0, 0, 8], [10, 0, 0, 2], [10, 0, 0, 2], true, [0, 0, 0, 6, 10, 0, 0, 2], [0, 0, 0, 6, 10, 0, 0, 2], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endMarkerGoesAfterTheSwitch.watch : Watch endMarkerGoesAfterTheSwitch where read := observe endMarkersSent

/-- The response that accepts a modification of the F-TEID in the Outer Header Creation of a FAR. `switched`: the UP function had switched to the new F-TEID.
From: 29.244 5.3.2 -/
structure FteidSwitch where
  switched : Bool
deriving DecidableEq
def fteidSwitches (s : PfcpStep) : List FteidSwitch := match s.happens with
  | .passes r (some q) =>
    if r.message.is .sessionModificationResponse && r.message.accepts && (q.message.all.contents 10).any fun o => ((elementsOf (((elementsOf o).first 11).getD [])).first 84).isSome
    then ((s.before.node r.source).knows .fteidsSwitched).toList.map (⟨·⟩) else []
  | _ => []

/-- When a PFCP Session Modification Request modifies the F-TEID in the Outer Header Creation of a FAR, the UP function sends its response only after it has switched to the new F-TEID. -/
abbrev responseComesAfterTheSwitch : Rule FteidSwitch where
  sources := [⟨"29.244", "5.3.2"⟩, ⟨"23.501", "5.8.2.9.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.switched = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseComesAfterTheSwitch.watch : Watch responseComesAfterTheSwitch where read := observe fteidSwitches

/-! ## 5G UPF -/

/-- What an SMF does to insert an Uplink Classifier or a Branching Point, or to remove one, with its last request. `pdnType`: the PDN Type of the session, when known: 1 IPv4, 2 IPv6, 3 IPv4v6, 4 Non-IP, 5 Ethernet. `uplink`, `downlink`: how many PDRs of each direction it creates; `uplinkRouted`, `downlinkRouted`: all of them have a FAR that forwards. `touchesUplink`: it removes a PDR or updates one or a FAR; `removes`: it removes a PDR.
From: 29.244 5.17.2 -/
structure ClassifierChange where
  splitter : Splitter := .uplinkClassifier
  insert : Bool
  done : Bool
  uplink : Nat := 0
  downlink : Nat := 0
  uplinkRouted : Bool := false
  downlinkRouted : Bool := false
  touchesUplink : Bool := false
  removes : Bool := false
  pdnType : Option Nat := none
deriving DecidableEq
def classifierChanges (s : PfcpStep) : List ClassifierChange := match s.happens with
  | .acts n (.changesClassifier w i b) => match (s.before.node n).lastSent with
    | some m => match s.before.contentAsked m with
      | some c =>
        let l := m.message.all
        let created := ((rulesBy (·.create) l).filter (·.kind == 1)).map (pdrSeen c.rules)
        let up := created.filter (·.source == some 0); let down := created.filter fun p => p.source.isSome && p.source != some 0 && p.source != some 3
        [⟨w, i, b, up.length, down.length, up.all (·.forwards), down.all (·.forwards), (l.contents 15).length ≥ 2 || !(l.contents 10).isEmpty || !(l.contents 9).isEmpty, !(l.contents 15).isEmpty, (c.own.first 113).map fun o => (o.getD 0 0).toNat % 8⟩]
      | none => []
    | none => []
  | _ => []

/-- The SMF may insert an Uplink Classifier or a Branching Point, during the establishment or a modification of a PDU session, by provisioning two or more uplink PDRs with FARs that route the traffic towards the PDU Session Anchors, and two or more downlink PDRs with one or more FARs that route it towards the UE. -/
abbrev classifierMayBeInserted : Rule ClassifierChange where
  sources := [⟨"29.244", "5.17.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.insert = true
  demands x := x.done = true ∧ 2 ≤ x.uplink ∧ 2 ≤ x.downlink ∧ x.uplinkRouted = true ∧ x.downlinkRouted = true
  respected := ⟨.uplinkClassifier, true, true, 2, 2, true, true, false, false, some 1⟩
  broken := ⟨.uplinkClassifier, true, false, 0, 0, false, false, false, false, some 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def classifierMayBeInserted.watch : Watch classifierMayBeInserted where read := observe classifierChanges

/-- The SMF may remove an Uplink Classifier or a Branching Point during a modification, by removing the uplink PDRs that were set up for the PDU Session Anchor to remove, or modifying their FAR, and by removing the downlink PDRs. -/
abbrev classifierMayBeRemoved : Rule ClassifierChange where
  sources := [⟨"29.244", "5.17.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.insert = false
  demands x := x.done = true ∧ x.touchesUplink = true ∧ x.removes = true
  respected := ⟨.uplinkClassifier, false, true, 0, 0, true, true, true, true, some 1⟩
  broken := ⟨.uplinkClassifier, false, false, 0, 0, true, true, false, false, some 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def classifierMayBeRemoved.watch : Watch classifierMayBeRemoved where read := observe classifierChanges

/-- An Uplink Classifier is for PDU sessions of the types IPv4, IPv6, IPv4v6 and Ethernet; a Branching Point is for those of the type IPv6. -/
abbrev classifierNeedsItsPduSessionType : Rule ClassifierChange where
  sources := [⟨"29.244", "5.17.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.insert = true ∧ x.done = true ∧ x.pdnType.isSome = true
  demands x := ∀ t ∈ x.pdnType, if x.splitter = .branchingPoint then t = 2 else t ∈ [1, 2, 3, 5]
  respected := ⟨.uplinkClassifier, true, true, 2, 2, true, true, false, false, some 1⟩
  broken := ⟨.branchingPoint, true, true, 2, 2, true, true, false, false, some 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def classifierNeedsItsPduSessionType.watch : Watch classifierNeedsItsPduSessionType where read := observe classifierChanges

/-- How downlink data is forwarded during a handover between 5GS and EPS.
From: 29.244 5.17.3 -/
structure HandoverForwarding where
  direct : Bool
  indirect : Bool
deriving DecidableEq
def handoverForwardings (s : PfcpStep) : List HandoverForwarding := match s.happens with
  | .acts _ (.handsOver d i) => [⟨d, i⟩]
  | _ => []

/-- Downlink data may be forwarded during a handover between 5GS and EPS, either directly or indirectly. -/
abbrev downlinkMayBeForwardedDuringHandover : Rule HandoverForwarding where
  sources := [⟨"29.244", "5.17.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies _ := True
  demands x := x.direct ≠ x.indirect
  respected := ⟨false, true⟩
  broken := ⟨false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def downlinkMayBeForwardedDuringHandover.watch : Watch downlinkMayBeForwardedDuringHandover where read := observe handoverForwardings

end FiveG.Pfcp
