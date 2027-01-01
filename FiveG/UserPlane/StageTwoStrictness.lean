import FiveG.UserPlane.StageTwoAdditions
import FiveG.UserPlane.Reselection

/-! What the clauses of the stage 2 on the user plane ask besides, found when their rules were read once more: the values and the effects of a FAR (23.501 5.8.5.6), DNS server information (23.501 5.8.2.2.1), the PFDs (23.502 4.4.3.5), the pause of charging (23.502 4.4.4), and the restoration without a binding indication (23.527 6.5.3, 6.6.3) and of the data of the UDR (23.527 6.7.1).
The acts of `StrictNote` are of a vocabulary of their own, and change no state: each says by itself all that it is judged on. -/
namespace FiveG.UserPlane
open FiveG.Gtpu (Packs Said pack unpack join partsOf part packsIn)

/-! ## What a node says -/

/-- How a FAR gives the transport level marking.
From: 23.501 5.8.5.6 -/
inductive MarkingOrigin where
  | explicitValue
  | fromIncomingPacket
  | byImportance
deriving DecidableEq
instance : Packs MarkingOrigin := packsIn [.explicitValue, .fromIncomingPacket, .byImportance] .explicitValue
/-- The destination interface in a FAR. `other`: any value that the table does not have.
From: 23.501 5.8.5.6 -/
inductive FarDestination where
  | accessSide
  | coreSide
  | smf
  | n6Lan
  | vnInternal
  | other
deriving DecidableEq
instance : Packs FarDestination := packsIn [.accessSide, .coreSide, .smf, .n6Lan, .vnInternal, .other] .other
/-- The Header Handling Action in a FAR. `other`: any value that the table does not have.
From: 23.501 5.8.5.6 -/
inductive HandledHeader where
  | detect
  | remove
  | replace
  | insert
  | other
deriving DecidableEq
instance : Packs HandledHeader := packsIn [.detect, .remove, .replace, .insert, .other] .other
/-- The Header Handling Condition in a FAR. `other`: any value that the table does not have.
From: 23.501 5.8.5.6 -/
inductive HandledWhen where
  | firstMatch
  | everyMatch
  | other
deriving DecidableEq
instance : Packs HandledWhen := packsIn [.firstMatch, .everyMatch, .other] .other
/-- Where the endpoint address of a consumer is configured in its NF profile. `elsewhere`: it is not one of the same NF instance, but of an instance of the same set or of a backup.
From: 23.527 6.6.3 -/
inductive EndpointLevel where
  | nfInstance
  | serviceInstance
  | elsewhere
deriving DecidableEq
instance : Packs EndpointLevel := packsIn [.nfInstance, .serviceInstance, .elsewhere] .elsewhere

/-- What a node says that it did.
From: 23.501 5.8.5.6, 23.502 4.4.3.5, 23.502 4.4.4, 23.527 6.6.3, 23.527 6.7.1 -/
inductive StrictNote where
  /-- The UPF forwards with a FAR on a path that changes. `asked`: the FAR has the instruction to send end marker packets; `built`, `sent`: it constructed them, it sent them out. -/
  | sendsEndMarkers (asked : Bool) (built : Bool) (sent : Bool)
  /-- The UPF forwards a packet with a FAR that has a transport level marking. `origin`: how the FAR gives the value; `due`: the value that results for this packet, which is the explicit one, the one that the UPF derives from the marking stored of the incoming packet, or the one listed for the PDU Set Importance of the packet; `marked`: the marking of the packet sent, if it has one. -/
  | marksAPacket (origin : MarkingOrigin) (due : Nat) (marked : Option Nat)
  /-- The SMF writes a FAR that forwards. `destination`: its destination interface; `action`, `condition`: the Header Handling Action and the Header Handling Condition of its Header Handling Control Rule, if they are there. -/
  | writesAFar (destination : FarDestination) (action : Option HandledHeader) (condition : Option HandledWhen)
  /-- The SMF is given a PCC rule for an Application Identifier. `held`: the UPF already has the PFDs of it; `cached`: the SMF has them cached; `retrieved`: the SMF got them from the NEF (PFDF) because of this rule, before giving them; `provided`: it provides them to the UPF. -/
  | providesForANewRule (held : Bool) (cached : Bool) (retrieved : Bool) (provided : Bool)
  /-- The SMF sends a UPF a PFD management request. `session`: the N4 session to which it ties the request, if any. -/
  | sendsAPfdRequest (session : Option Nat)
  /-- A downlink packet of a PDU session without AN tunnel arrives at the UPF or V-UPF that buffers or discards it. `firstOfFlow`: it is the first of its QoS flow since there is no tunnel; `silenced`: the SMF told the UPF not to send Data Notifications; `paused`: the operator has the charging paused in such a case; `notified`: the UPF sends the SMF a Data Notification. -/
  | hasPacketsWithoutTunnel (firstOfFlow : Bool) (silenced : Bool) (paused : Bool) (notified : Bool)
  /-- The V-SMF pauses the charging of a PDU session, its criteria being met. `homeRouted`: the session is home routed; `enabled`: the H-SMF had told that the pause is enabled for this session; `informed`: the V-SMF sends the H-SMF an Nsmf_PDUSession_Update request with the Start Pause of Charging indication. -/
  | pausesForTheHomeSmf (homeRouted : Bool) (enabled : Bool) (informed : Bool)
  /-- The H-SMF lets the V-SMF pause the charging of a home routed PDU session. `marked`: the Nsmf_PDUSession_Create Response of the establishment has the PDU Session Charging Pause Enabled indication. -/
  | enablesThePause (marked : Bool)
  /-- The H-SMF pauses the charging and the usage monitoring of a home routed PDU session with the pause of charging, or ends such a pause. `resumes`: it ends the pause; `indicated`: it received for this an Nsmf_PDUSession_Update request with the indication for it, Start Pause of Charging or Stop Pause of Charging. -/
  | changesHomeCharging (resumes : Bool) (indicated : Bool)
  /-- Without a binding indication, a producer or an SCP selects another instance or endpoint of a consumer that became unavailable, for the notifications or callback requests about a session context. `capable`: what it selects can receive them; `sameInstance`: it stays in the same NF instance; `level`: where the endpoint address that it uses is configured; `serviceKnown`: it knows the name of the NF service to which the notifications go; `sharedStorage`: the consumer registered in its NF profile that it can keep its resources in a storage shared by the instances of this service. -/
  | turnsToAnotherConsumer (capable : Bool) (sameInstance : Bool) (level : EndpointLevel) (serviceKnown : Bool) (sharedStorage : Bool)
  /-- A consumer of the UDR or of the UDM records the lastSynchronizationTime of temporary data. `utc`: the time is expressed in UTC. -/
  | recordsSynchronization (utc : Bool)
deriving DecidableEq
instance : Said StrictNote where
  words
    | .sendsEndMarkers .. => "User plane, strictly: sends the end markers of a FAR"
    | .marksAPacket .. => "User plane, strictly: marks a packet as a FAR says"
    | .writesAFar .. => "User plane, strictly: writes a FAR"
    | .providesForANewRule .. => "User plane, strictly: provides the PFDs of a new PCC rule"
    | .sendsAPfdRequest .. => "User plane, strictly: sends a PFD management request"
    | .hasPacketsWithoutTunnel .. => "User plane, strictly: has downlink packets without a tunnel"
    | .pausesForTheHomeSmf .. => "User plane, strictly: pauses charging in the visited network"
    | .enablesThePause .. => "User plane, strictly: enables the pause of charging"
    | .changesHomeCharging .. => "User plane, strictly: changes the charging at home"
    | .turnsToAnotherConsumer .. => "User plane, strictly: turns to another consumer instance"
    | .recordsSynchronization .. => "User plane, strictly: records a synchronization time"
  data
    | .sendsEndMarkers a0 a1 a2 => join [pack a0, pack a1, pack a2]
    | .marksAPacket a0 a1 a2 => join [pack a0, pack a1, pack a2]
    | .writesAFar a0 a1 a2 => join [pack a0, pack a1, pack a2]
    | .providesForANewRule a0 a1 a2 a3 => join [pack a0, pack a1, pack a2, pack a3]
    | .sendsAPfdRequest a0 => join [pack a0]
    | .hasPacketsWithoutTunnel a0 a1 a2 a3 => join [pack a0, pack a1, pack a2, pack a3]
    | .pausesForTheHomeSmf a0 a1 a2 => join [pack a0, pack a1, pack a2]
    | .enablesThePause a0 => join [pack a0]
    | .changesHomeCharging a0 a1 => join [pack a0, pack a1]
    | .turnsToAnotherConsumer a0 a1 a2 a3 a4 => join [pack a0, pack a1, pack a2, pack a3, pack a4]
    | .recordsSynchronization a0 => join [pack a0]
  ofWords w o := let l := partsOf o; match w with
    | "User plane, strictly: sends the end markers of a FAR" => some (.sendsEndMarkers (part l 0) (part l 1) (part l 2))
    | "User plane, strictly: marks a packet as a FAR says" => some (.marksAPacket (part l 0) (part l 1) (part l 2))
    | "User plane, strictly: writes a FAR" => some (.writesAFar (part l 0) (part l 1) (part l 2))
    | "User plane, strictly: provides the PFDs of a new PCC rule" => some (.providesForANewRule (part l 0) (part l 1) (part l 2) (part l 3))
    | "User plane, strictly: sends a PFD management request" => some (.sendsAPfdRequest (part l 0))
    | "User plane, strictly: has downlink packets without a tunnel" => some (.hasPacketsWithoutTunnel (part l 0) (part l 1) (part l 2) (part l 3))
    | "User plane, strictly: pauses charging in the visited network" => some (.pausesForTheHomeSmf (part l 0) (part l 1) (part l 2))
    | "User plane, strictly: enables the pause of charging" => some (.enablesThePause (part l 0))
    | "User plane, strictly: changes the charging at home" => some (.changesHomeCharging (part l 0) (part l 1))
    | "User plane, strictly: turns to another consumer instance" => some (.turnsToAnotherConsumer (part l 0) (part l 1) (part l 2) (part l 3) (part l 4))
    | "User plane, strictly: records a synchronization time" => some (.recordsSynchronization (part l 0))
    | _ => none
/-- The event in which `node` says this. The time is the number. -/
def strictlySays (node : String) (a : StrictNote) (n : Nat) : Event := FiveG.Gtpu.say n n node a
/-- What `f` finds in each of these acts, with the number of the event. -/
def observeStrict {α : Type} (f : StrictNote → List α) (es : List Event) : List (Nat × α) := es.flatMap fun
  | .inside n _ _ what data => match (Said.ofWords what data : Option StrictNote) with
    | some a => (f a).map (n, ·)
    | none => []
  | .packet _ => []

/-! ## DNS server information (23.501 5.8.2.2.1) -/

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def dnsInformationComesWithAnAddress.table : List (Line PlaneDeed PlaneCase) := [(.givesDnsServerInformation, [], [.allocatingAddress])]
/-- The UPF gives the SMF the DNS server information of a network instance only while it allocates a UE IP address, and at no other time. -/
abbrev dnsInformationComesWithAnAddress : Rule (Conduct PlaneDeed PlaneCase [.givesDnsServerInformation]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called dnsInformationComesWithAnAddress.table = true
  demands x := x.done = false
  respected := ⟨.givesDnsServerInformation, [.dnsInformationConfigured], false⟩
  broken := ⟨.givesDnsServerInformation, [.dnsInformationConfigured], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnsInformationComesWithAnAddress.watch : Watch dnsInformationComesWithAnAddress where read := planeConducts [.givesDnsServerInformation]

/-! ## The Forwarding Action Rule (23.501 5.8.5.6) -/

/-- A path that changes, for a UPF with a FAR. `asked`: the FAR has it send end marker packets. `built`, `sent`: it constructed them, and sent them out.
From: 23.501 5.8.5.6 -/
structure EndMarkersOfAFar where
  asked : Bool
  built : Bool
  sent : Bool
deriving DecidableEq
/-- When the FAR has the instruction to send end marker packets, the UPF constructs them and sends them out. The table points for this to a clause on another subject; on which tunnel they go, and after which packet, is in `upfBuildsEndMarkersOnRequest`. -/
abbrev endMarkersAreBuiltAndSent : Rule EndMarkersOfAFar where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.asked = true
  demands x := x.built = true ∧ x.sent = true
  respected := ⟨true, true, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endMarkersAreBuiltAndSent.watch : Watch endMarkersAreBuiltAndSent where read := observeStrict fun
  | .sendsEndMarkers asked built sent => [(⟨asked, built, sent⟩ : EndMarkersOfAFar)]
  | _ => []

/-- A packet that the UPF forwards with a FAR that gives a transport level marking: how the value is given, the value that results for this packet, and the one written.
From: 23.501 5.8.5.6 -/
structure MarkedPacket where
  origin : MarkingOrigin
  due : Nat
  marked : Option Nat
deriving DecidableEq
/-- The UPF gives an outgoing packet the transport level marking that the FAR provides: the explicit value, the value derived from the marking of the incoming packet, or, in the downlink direction, the value listed for the PDU Set Importance. A packet with another marking, or none, is not marked as the FAR says. -/
abbrev packetsAreMarkedAsTheFarSays : Rule MarkedPacket where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["UPF"]
  applies _ := True
  demands x := x.marked = some x.due
  respected := ⟨.explicitValue, 46, some 46⟩
  broken := ⟨.fromIncomingPacket, 34, some 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetsAreMarkedAsTheFarSays.watch : Watch packetsAreMarkedAsTheFarSays where read := observeStrict fun
  | .marksAPacket origin due marked => [(⟨origin, due, marked⟩ : MarkedPacket)]
  | _ => []

/-- What the SMF writes in a FAR: the destination interface, and the action and the condition of its Header Handling Control Rule, if they are there.
From: 23.501 5.8.5.6 -/
structure FarValues where
  destination : FarDestination
  action : Option HandledHeader
  condition : Option HandledWhen
deriving DecidableEq
/-- The destination interface is the access side, the core side, the SMF, the N6-LAN or 5G VN internal; a Header Handling Action is to detect, remove, replace or insert; a Header Handling Condition is the first match or every match. The table gives no other value. -/
abbrev farValuesAreOfTheTable : Rule FarValues where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies _ := True
  demands x := x.destination ≠ .other ∧ x.action ≠ some .other ∧ x.condition ≠ some .other
  respected := ⟨.coreSide, none, none⟩
  broken := ⟨.coreSide, some .other, some .everyMatch⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farValuesAreOfTheTable.watch : Watch farValuesAreOfTheTable where read := observeStrict fun
  | .writesAFar destination action condition => [(⟨destination, action, condition⟩ : FarValues)]
  | _ => []

/-! ## PFDs (23.502 4.4.3.5) -/

/-- A PCC rule given for an Application Identifier. `held`: the UPF already has its PFDs. `cached`: the SMF has them cached. `retrieved`: the SMF got them from the NEF (PFDF) because of this rule. `provided`: it provides them to the UPF.
From: 23.502 4.4.3.5 -/
structure PfdsForANewRule where
  held : Bool
  cached : Bool
  retrieved : Bool
  provided : Bool
deriving DecidableEq
/-- When the PFDs of the Application Identifier of a new PCC rule are neither at the UPF nor cached, the SMF retrieves them from the NEF (PFDF), and then provides them. -/
abbrev missingPfdsAreRetrieved : Rule PfdsForANewRule where
  sources := [⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.held = false ∧ x.cached = false
  demands x := x.retrieved = true ∧ x.provided = true
  respected := ⟨false, false, true, true⟩
  broken := ⟨false, false, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingPfdsAreRetrieved.watch : Watch missingPfdsAreRetrieved where read := observeStrict fun
  | .providesForANewRule held cached retrieved provided => [(⟨held, cached, retrieved, provided⟩ : PfdsForANewRule)]
  | _ => []

/-- A new PCC rule leads to a provision of PFDs only if the UPF does not have them yet: for an Application Identifier whose PFDs it holds, the SMF does not provide them again because of the rule. An update from the NEF (PFDF) is another trigger. -/
abbrev heldPfdsAreNotGivenAgain : Rule PfdsForANewRule where
  sources := [⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.held = true
  demands x := x.provided = false
  respected := ⟨true, true, false, false⟩
  broken := ⟨true, true, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldPfdsAreNotGivenAgain.watch : Watch heldPfdsAreNotGivenAgain where read := observeStrict fun
  | .providesForANewRule held cached retrieved provided => [(⟨held, cached, retrieved, provided⟩ : PfdsForANewRule)]
  | _ => []

/-- A PFD management request. `session`: the N4 session to which the SMF ties it, if any.
From: 23.502 4.4.3.5 -/
structure PfdRequestSent where
  session : Option Nat
deriving DecidableEq
/-- The N4 PFD management is a procedure of the node: its request belongs to no PDU session, so the SMF ties it to no N4 session. -/
abbrev pfdRequestIsOfTheNode : Rule PfdRequestSent where
  sources := [⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies _ := True
  demands x := x.session = none
  respected := ⟨none⟩
  broken := ⟨some 11⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdRequestIsOfTheNode.watch : Watch pfdRequestIsOfTheNode where read := observeStrict fun
  | .sendsAPfdRequest session => [(⟨session⟩ : PfdRequestSent)]
  | _ => []

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ruleLessPfdsSurviveAnUpdate.table : List (Line N4Deed N4Case) := [(.removesPfds, [.noActiveRule, .pfdUpdateReceived], [.cachingTimerExpired])]
/-- An update from the NEF (PFDF) is a trigger only while active PCC rules refer to the Application Identifier. Without such a rule, it does not have the SMF remove the PFDs at the UPF before their caching timer expires. -/
abbrev ruleLessPfdsSurviveAnUpdate : Rule (Conduct N4Deed N4Case [.removesPfds]) where
  sources := [⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called ruleLessPfdsSurviveAnUpdate.table = true
  demands x := x.done = false
  respected := ⟨.removesPfds, [.noActiveRule, .pfdUpdateReceived], false⟩
  broken := ⟨.removesPfds, [.noActiveRule, .pfdUpdateReceived], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleLessPfdsSurviveAnUpdate.watch : Watch ruleLessPfdsSurviveAnUpdate where read := n4Conducts [.removesPfds]

/-! ## The pause of charging (23.502 4.4.4) -/

/-- A downlink packet of a PDU session without AN tunnel. `firstOfFlow`: the first one of its QoS flow. `silenced`: the SMF told the UPF not to send Data Notifications. `paused`: the operator has the charging paused in such a case. `notified`: the UPF sent a Data Notification.
From: 23.502 4.4.4 -/
structure PacketWithoutTunnel where
  firstOfFlow : Bool
  silenced : Bool
  paused : Bool
  notified : Bool
deriving DecidableEq
/-- Whatever the operator chose about the pause of charging, the UPF or V-UPF sends a Data Notification for the downlink packets as 4.2.3.3 has it: for the first packet of any QoS flow, unless the SMF told it before not to. -/
abbrev pauseKeepsDataNotifications : Rule PacketWithoutTunnel where
  sources := [⟨"23.502", "4.4.4"⟩]
  strength := .must
  actors := ["UPF", "V-UPF"]
  applies x := x.firstOfFlow = true ∧ x.silenced = false
  demands x := x.notified = true
  respected := ⟨true, false, true, true⟩
  broken := ⟨true, false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pauseKeepsDataNotifications.watch : Watch pauseKeepsDataNotifications where read := observeStrict fun
  | .hasPacketsWithoutTunnel firstOfFlow silenced paused notified => [(⟨firstOfFlow, silenced, paused, notified⟩ : PacketWithoutTunnel)]
  | _ => []

/-- A pause of charging by the V-SMF. `homeRouted`: the PDU session is home routed. `enabled`: the H-SMF had told that the pause is enabled for it. `informed`: the V-SMF sent the Start Pause of Charging indication in an Nsmf_PDUSession_Update request.
From: 23.502 4.4.4 -/
structure PauseInTheVisitedNetwork where
  homeRouted : Bool
  enabled : Bool
  informed : Bool
deriving DecidableEq
/-- A V-SMF that pauses the charging of a home routed PDU session for which the H-SMF enabled the pause sends the H-SMF an Nsmf_PDUSession_Update request with the Start Pause of Charging indication. Without this enabling nothing is sent: see `homePauseNeedsToBeEnabled`. -/
abbrev visitedPauseIsToldHome : Rule PauseInTheVisitedNetwork where
  sources := [⟨"23.502", "4.4.4"⟩]
  strength := .must
  actors := ["V-SMF"]
  applies x := x.homeRouted = true ∧ x.enabled = true
  demands x := x.informed = true
  respected := ⟨true, true, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedPauseIsToldHome.watch : Watch visitedPauseIsToldHome where read := observeStrict fun
  | .pausesForTheHomeSmf homeRouted enabled informed => [(⟨homeRouted, enabled, informed⟩ : PauseInTheVisitedNetwork)]
  | _ => []

/-- An H-SMF that enables the pause of charging for a home routed PDU session. `marked`: the Nsmf_PDUSession_Create Response has the PDU Session Charging Pause Enabled indication.
From: 23.502 4.4.4
Differs: FiveG.Gtpu.PeerMarking, an indication to a V-SMF, not a mark kept of a GTP-U peer -/
structure PauseEnabled where
  marked : Bool
deriving DecidableEq
/-- The H-SMF is free to enable the pause for a PDU session; when it does, it says it with the PDU Session Charging Pause Enabled indication, in the Nsmf_PDUSession_Create Response of the establishment. -/
abbrev pauseIsEnabledInTheCreateResponse : Rule PauseEnabled where
  sources := [⟨"23.502", "4.4.4"⟩]
  strength := .must
  actors := ["H-SMF"]
  applies _ := True
  demands x := x.marked = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pauseIsEnabledInTheCreateResponse.watch : Watch pauseIsEnabledInTheCreateResponse where read := observeStrict fun
  | .enablesThePause marked => [(⟨marked⟩ : PauseEnabled)]
  | _ => []

/-- A change of the charging of a home routed PDU session by the H-SMF with the pause of charging. `resumes`: it ends a pause, otherwise it starts one. `indicated`: it received the indication for it from the V-SMF.
From: 23.502 4.4.4 -/
structure HomeChargingChanged where
  resumes : Bool
  indicated : Bool
deriving DecidableEq
/-- The H-SMF starts a pause of the charging and usage monitoring of a home routed PDU session only on a Start Pause of Charging indication of the V-SMF, and ends it only on a Stop Pause of Charging one. What stops the charging for another reason, such as the end of the PDU session, is no such act. -/
abbrev homeChargingWaitsForTheIndication : Rule HomeChargingChanged where
  sources := [⟨"23.502", "4.4.4"⟩]
  strength := .must
  actors := ["H-SMF"]
  applies _ := True
  demands x := x.indicated = true
  respected := ⟨false, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeChargingWaitsForTheIndication.watch : Watch homeChargingWaitsForTheIndication where read := observeStrict fun
  | .changesHomeCharging resumes indicated => [(⟨resumes, indicated⟩ : HomeChargingChanged)]
  | _ => []

/-! ## Restoration (23.527 6.5.3, 6.6.3, 6.7.1) -/

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def reachableProducerIsKept.table : List (Line RestoringDeed RestoringCase) := [(.scpReselectsProducer, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], [.targetNotReachable])]
/-- The SCP to which the reselection is delegated does not reselect a producer instance while the one that the request names, in 3gpp-Sbi-Target-apiRoot or in the target URI, is reachable. -/
abbrev reachableProducerIsKept : Rule (Conduct RestoringDeed RestoringCase [.scpReselectsProducer]) where
  sources := [⟨"23.527", "6.5.3"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.called reachableProducerIsKept.table = true
  demands x := x.done = false
  respected := ⟨.scpReselectsProducer, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated, .anotherTargetExists], false⟩
  broken := ⟨.scpReselectsProducer, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated, .anotherTargetExists], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachableProducerIsKept.watch : Watch reachableProducerIsKept where read := restoringConducts [.scpReselectsProducer]

/-- The instance or endpoint of a consumer to which a producer or an SCP turns without a binding indication. `capable`: it can receive the notifications or callback requests about the session context.
From: 23.527 6.6.3 -/
structure ConsumerTaken where
  capable : Bool
deriving DecidableEq
/-- Without a binding indication, what the producer or the SCP selects in place of a consumer that became unavailable is able to receive the notifications or callback requests about the session context. -/
abbrev newConsumerCanReceive : Rule ConsumerTaken where
  sources := [⟨"23.527", "6.6.3"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies _ := True
  demands x := x.capable = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newConsumerCanReceive.watch : Watch newConsumerCanReceive where read := observeStrict fun
  | .turnsToAnotherConsumer capable _ _ _ _ => [(⟨capable⟩ : ConsumerTaken)]
  | _ => []

/-- Another endpoint address inside the same consumer NF instance. `level`: where it is configured in the NF profile. `serviceKnown`: the name of the NF service to which the notifications go is known. `sharedStorage`: the consumer registered that it can keep its resources in a storage shared by the instances of this service.
From: 23.527 6.6.3 -/
structure EndpointTaken where
  level : EndpointLevel
  serviceKnown : Bool
  sharedStorage : Bool
deriving DecidableEq
/-- Inside the same NF instance, an endpoint address of the level of the NF service instance is used only when the name of the NF service is known and the consumer registered the capability of a storage shared by the instances of this service. One of the level of the NF instance has no such condition. -/
abbrev serviceEndpointNeedsSharedStorage : Rule EndpointTaken where
  sources := [⟨"23.527", "6.6.3"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.level = .serviceInstance
  demands x := x.serviceKnown = true ∧ x.sharedStorage = true
  respected := ⟨.serviceInstance, true, true⟩
  broken := ⟨.serviceInstance, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceEndpointNeedsSharedStorage.watch : Watch serviceEndpointNeedsSharedStorage where read := observeStrict fun
  | .turnsToAnotherConsumer _ sameInstance level serviceKnown sharedStorage => if sameInstance then [(⟨level, serviceKnown, sharedStorage⟩ : EndpointTaken)] else []
  | _ => []

/-- The lastSynchronizationTime of temporary data that a consumer records. `utc`: it is expressed in UTC.
From: 23.527 6.7.1 -/
structure SynchronizationRecorded where
  utc : Bool
deriving DecidableEq
/-- The lastSynchronizationTime that the consumers of the UDR and of the UDM record with their data is in UTC, as the times of the notification are, so that the two can be compared. -/
abbrev synchronizationTimeIsUtc : Rule SynchronizationRecorded where
  sources := [⟨"23.527", "6.7.1"⟩]
  strength := .must
  actors := ["UDM", "PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies _ := True
  demands x := x.utc = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronizationTimeIsUtc.watch : Watch synchronizationTimeIsUtc where read := observeStrict fun
  | .recordsSynchronization utc => [(⟨utc⟩ : SynchronizationRecorded)]
  | _ => []

/-! ## Together -/

/-- Each rule of the subject below meets one of its cases, and is followed. -/
def strictCourse : List Event := [
  strictlySays "upf" (.sendsEndMarkers true true true) 1,
  strictlySays "upf" (.marksAPacket .explicitValue 46 (some 46)) 2,
  strictlySays "upf" (.marksAPacket .fromIncomingPacket 34 (some 34)) 3,
  strictlySays "upf" (.marksAPacket .byImportance 26 (some 26)) 4,
  strictlySays "smf" (.writesAFar .n6Lan (some .insert) (some .firstMatch)) 5,
  strictlySays "smf" (.providesForANewRule false false true true) 6,
  strictlySays "smf" (.providesForANewRule true true false false) 7,
  strictlySays "smf" (.sendsAPfdRequest none) 8,
  strictlySays "v-upf" (.hasPacketsWithoutTunnel true false true true) 9,
  strictlySays "v-smf" (.pausesForTheHomeSmf true true true) 10,
  strictlySays "h-smf" (.enablesThePause true) 11,
  strictlySays "h-smf" (.changesHomeCharging false true) 12,
  strictlySays "h-smf" (.changesHomeCharging true true) 13,
  strictlySays "scp" (.turnsToAnotherConsumer true true .serviceInstance true true) 14,
  strictlySays "pcf" (.recordsSynchronization true) 15,
  planeSays 16 "upf" .givesDnsServerInformation [.dnsInformationConfigured] false,
  n4Says 17 "smf" .removesPfds [.noActiveRule, .pfdUpdateReceived] false,
  restoringSays 18 "scp" .scpReselectsProducer [.noBindingAvailable, .indirectCommunication, .reselectionDelegated] false]

def strictSubject : Subject where
  title := "User plane, stage 2: values of a FAR, PFDs, the pause of charging, and what a reselection needs"
  members := [⟨dnsInformationComesWithAnAddress.watch⟩, ⟨ruleLessPfdsSurviveAnUpdate.watch⟩, ⟨reachableProducerIsKept.watch⟩, ⟨endMarkersAreBuiltAndSent.watch⟩, ⟨packetsAreMarkedAsTheFarSays.watch⟩, ⟨farValuesAreOfTheTable.watch⟩, ⟨missingPfdsAreRetrieved.watch⟩, ⟨heldPfdsAreNotGivenAgain.watch⟩, ⟨pfdRequestIsOfTheNode.watch⟩, ⟨pauseKeepsDataNotifications.watch⟩, ⟨visitedPauseIsToldHome.watch⟩, ⟨pauseIsEnabledInTheCreateResponse.watch⟩, ⟨homeChargingWaitsForTheIndication.watch⟩, ⟨newConsumerCanReceive.watch⟩, ⟨serviceEndpointNeedsSharedStorage.watch⟩, ⟨synchronizationTimeIsUtc.watch⟩]
  scenario := strictCourse
  together := Or.inr (by decide +kernel)

/-! ## Pairs: two rules on one deed in cases that cannot hold together -/

theorem dnsInformationComesWithAnAddress_dnsInformationOnlyIfConfigured : Apart dnsInformationComesWithAnAddress dnsInformationOnlyIfConfigured := ⟨fun x ha hb => Conduct.apart (a := dnsInformationComesWithAnAddress.table) (b := dnsInformationOnlyIfConfigured.table) (by decide +kernel) x ha hb⟩
theorem ruleLessPfdsSurviveAnUpdate_expiredPfdsAreRemoved : Apart ruleLessPfdsSurviveAnUpdate expiredPfdsAreRemoved := ⟨fun x ha hb => Conduct.apart (a := ruleLessPfdsSurviveAnUpdate.table) (b := expiredPfdsAreRemoved.table) (by decide +kernel) x ha hb⟩
theorem ruleLessPfdsSurviveAnUpdate_neededPfdsStay : Apart ruleLessPfdsSurviveAnUpdate neededPfdsStay := ⟨fun x ha hb => Conduct.apart (a := ruleLessPfdsSurviveAnUpdate.table) (b := neededPfdsStay.table) (by decide +kernel) x ha hb⟩
theorem ruleLessPfdsSurviveAnUpdate_pfdsStayUntilTheirTimerExpires : Apart ruleLessPfdsSurviveAnUpdate pfdsStayUntilTheirTimerExpires := ⟨fun x ha hb => Conduct.apart (a := ruleLessPfdsSurviveAnUpdate.table) (b := pfdsStayUntilTheirTimerExpires.table) (by decide +kernel) x ha hb⟩
theorem reachableProducerIsKept_scpReselectsAUnreachableProducer : Apart reachableProducerIsKept scpReselectsAUnreachableProducer := ⟨fun x ha hb => Conduct.apart (a := reachableProducerIsKept.table) (b := scpReselectsAUnreachableProducer.table) (by decide +kernel) x ha hb⟩
theorem missingPfdsAreRetrieved_heldPfdsAreNotGivenAgain : Apart missingPfdsAreRetrieved heldPfdsAreNotGivenAgain := ⟨fun x h k => by simp_all⟩

end FiveG.UserPlane
