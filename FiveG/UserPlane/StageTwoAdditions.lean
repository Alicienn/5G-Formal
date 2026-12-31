import FiveG.UserPlane.N4Procedures
import FiveG.UserPlane.N4Values
import FiveG.UserPlane.Paths
import FiveG.UserPlane.ProfileRestoration
import FiveG.UserPlane.Addresses

/-! What single clauses of 23.501 5.8, 23.502 4.4 and 23.527 ask besides, found when their rules were read again: addresses and prefixes, MAC addresses, some attributes of a FAR, reports of the UPF, PFDs, the pause of charging, and steps of the restoration. Where the vocabulary of `PlaneEvents.lean`, `N4Events.lean` or `RestoringEvents.lean` has the deed, the rule uses it; the other acts are of a vocabulary of their own. They change no state: each says by itself all that it is judged on. -/
namespace FiveG.UserPlane
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs Said pack unpack join partsOf part packsIn)

/-! ## What a node says -/

/-- What a UE followed when it associated an application: a local configuration that asks for a way outside a PDU session, a URSP rule for the application, the other local configurations, or the URSP rule that matches all.
From: 23.503 6.1.2.2.1 -/
inductive PlacedBy where
  | outsideConfiguration
  | ruleForTheApplication
  | localConfiguration
  | ruleThatMatchesAll
deriving DecidableEq
instance : Packs PlacedBy := packsIn [.outsideConfiguration, .ruleForTheApplication, .localConfiguration, .ruleThatMatchesAll] .outsideConfiguration

/-- What a node says that it did.
From: 23.501 5.8.2.12, 23.501 5.8.2.2.1, 23.501 5.8.2.2.4, 23.501 5.8.5.6, 23.502 4.4.2.2, 23.502 4.4.3.5, 23.502 4.4.4, 23.527 4.4.3.2, 23.527 5.3.2.1, 23.527 6.6.1, 23.527 6.7.2, 23.527 9.4 -/
inductive StageTwoNote where
  /-- What the node can do with IPv6 stateless address autoconfiguration. `ipv6`: it supports IPv6; `lengths`: the lengths in bits of the prefixes that it can allocate, or be allocated, in this way. -/
  | sharesOutPrefixes (ipv6 : Bool) (lengths : List Nat)
  /-- The UE associates an application with a PDU session, or with a way outside one. `offload`: its local configuration asks for a way outside a PDU session for this application; `rule`: a URSP rule other than the one that matches all matches it; `configured`: the local configuration is applicable to it; `refused`: the network rejected the PDU session asked for according to this configuration; `matchAll`: there is a URSP rule that matches all; `followed`: what the UE followed. -/
  | placesAnApplication (offload : Bool) (rule : Bool) (configured : Bool) (refused : Bool) (matchAll : Bool) (followed : Option PlacedBy)
  /-- The SMF obtains, renews or releases the UE IP address of a PDU session that the external data network gives. `kept`: it keeps the state of this address. -/
  | followsAnExternalAddress (kept : Bool)
  /-- The SMF establishes or modifies the N4 session of a PDU session. `ethernet`: the PDU session is of type Ethernet; `asks`: the SMF asks the UPF over N4 to report the MAC addresses that the UE uses. -/
  | setsUpMacReports (ethernet : Bool) (asks : Bool)
  /-- The UPF applies a FAR with the destination interface "5G VN internal" to a packet. `session`, `group`: the N4 session of the FAR and its 5G VN group; `next`: the N4 session, with its group, whose active PDRs it then uses for this packet as if it had just come in; `none`: it did something else. -/
  | turnsAPacketInside (session : Nat) (group : Nat) (next : Option (List Nat))
  /-- The UPF receives the on-path N6 connection information of a FAR. `connectUdp`: the signalling method in it is connect-UDP; `proxy`: the address of the proxy in it; `connected`: the address with which the UPF then establishes a connection by this method. -/
  | meetsOnPathInformation (connectUdp : Bool) (proxy : Nat) (connected : Option Nat)
  /-- The SMF gives a header handling action in a FAR. `reporting`: its Header Handling Reporting is "yes"; `endpoints`: the notification endpoints that it names there. -/
  | asksForHeaderReports (reporting : Bool) (endpoints : List Nat)
  /-- The V-SMF sends the H-SMF a Start Pause of Charging indication for a PDU session. `enabled`: the H-SMF had told it, when the session was created, that the pause is enabled for this session. -/
  | hasTheHomeSmfPause (enabled : Bool)
  /-- An SMF rejected a PFCP Session Report Request of the UPF with "Redirection Requested". `named`: the addresses of the new entity in the response; `again`: the address to which the UPF sends the request again. -/
  | turnsToTheNewSmf (named : List Nat) (again : Option Nat)
  /-- The AMF has the answer of the 5G-AN about the resources of a PDU session. `commanded`: the AMF had sent the 5G-AN a PDU Session Resource Release Command; `told`: it acknowledges the release to the SMF. -/
  | endsAReleaseOfAn (commanded : Bool) (told : Bool)
  /-- A consumer invokes an NF service that will call back. `inSet`: the consumer is in an NF set or NF service set; `context`: it creates a session context for the callback; `bound`: this context is bound to the set; `shared`: all the instances of the set share its data. -/
  | invokesWithCallback (inSet : Bool) (context : Bool) (bound : Bool) (shared : Bool)
  /-- The AMF, on behalf of a TSCTSF that failed, asks an NG-RAN to stop the reports of the timing synchronization status. `reported`: the AMF receives from this NG-RAN reports meant for this TSCTSF. -/
  | hasTssReportsStopped (reported : Bool)
deriving DecidableEq
instance : Said StageTwoNote where
  words
    | .sharesOutPrefixes .. => "Stage two: can allocate prefixes by autoconfiguration"
    | .placesAnApplication .. => "Stage two: places an application"
    | .followsAnExternalAddress .. => "Stage two: follows an address of the data network"
    | .setsUpMacReports .. => "Stage two: sets up the reports of MAC addresses"
    | .turnsAPacketInside .. => "Stage two: turns a packet inside"
    | .meetsOnPathInformation .. => "Stage two: meets on-path connection information"
    | .asksForHeaderReports .. => "Stage two: asks for a header handling action"
    | .hasTheHomeSmfPause .. => "Stage two: has the home SMF pause the charging"
    | .turnsToTheNewSmf .. => "Stage two: turns to the new SMF"
    | .endsAReleaseOfAn .. => "Stage two: ends a release in the access network"
    | .invokesWithCallback .. => "Stage two: invokes a service that calls back"
    | .hasTssReportsStopped .. => "Stage two: has TSS reports stopped"
  data
    | .sharesOutPrefixes a0 a1 => join [pack a0, pack a1]
    | .placesAnApplication a0 a1 a2 a3 a4 a5 => join [pack a0, pack a1, pack a2, pack a3, pack a4, pack a5]
    | .followsAnExternalAddress a0 => join [pack a0]
    | .setsUpMacReports a0 a1 => join [pack a0, pack a1]
    | .turnsAPacketInside a0 a1 a2 => join [pack a0, pack a1, pack a2]
    | .meetsOnPathInformation a0 a1 a2 => join [pack a0, pack a1, pack a2]
    | .asksForHeaderReports a0 a1 => join [pack a0, pack a1]
    | .hasTheHomeSmfPause a0 => join [pack a0]
    | .turnsToTheNewSmf a0 a1 => join [pack a0, pack a1]
    | .endsAReleaseOfAn a0 a1 => join [pack a0, pack a1]
    | .invokesWithCallback a0 a1 a2 a3 => join [pack a0, pack a1, pack a2, pack a3]
    | .hasTssReportsStopped a0 => join [pack a0]
  ofWords w o := let l := partsOf o; match w with
    | "Stage two: can allocate prefixes by autoconfiguration" => some (.sharesOutPrefixes (part l 0) (part l 1))
    | "Stage two: places an application" => some (.placesAnApplication (part l 0) (part l 1) (part l 2) (part l 3) (part l 4) (part l 5))
    | "Stage two: follows an address of the data network" => some (.followsAnExternalAddress (part l 0))
    | "Stage two: sets up the reports of MAC addresses" => some (.setsUpMacReports (part l 0) (part l 1))
    | "Stage two: turns a packet inside" => some (.turnsAPacketInside (part l 0) (part l 1) (part l 2))
    | "Stage two: meets on-path connection information" => some (.meetsOnPathInformation (part l 0) (part l 1) (part l 2))
    | "Stage two: asks for a header handling action" => some (.asksForHeaderReports (part l 0) (part l 1))
    | "Stage two: has the home SMF pause the charging" => some (.hasTheHomeSmfPause (part l 0))
    | "Stage two: turns to the new SMF" => some (.turnsToTheNewSmf (part l 0) (part l 1))
    | "Stage two: ends a release in the access network" => some (.endsAReleaseOfAn (part l 0) (part l 1))
    | "Stage two: invokes a service that calls back" => some (.invokesWithCallback (part l 0) (part l 1) (part l 2) (part l 3))
    | "Stage two: has TSS reports stopped" => some (.hasTssReportsStopped (part l 0))
    | _ => none
/-- The event in which `node` says this. The time is the number. -/
def stageTwoSays (node : String) (a : StageTwoNote) (n : Nat) : Event := FiveG.Gtpu.say n n node a
/-- What `f` finds in each of these acts, with the number of the event. -/
def observeStageTwo {α : Type} (f : StageTwoNote → List α) (es : List Event) : List (Nat × α) := es.flatMap fun
  | .inside n _ _ what data => match (Said.ofWords what data : Option StageTwoNote) with
    | some a => (f a).map (n, ·)
    | none => []
  | .packet _ => []

/-! ## Addresses and prefixes -/

/-- What a node can do with IPv6 stateless address autoconfiguration: whether it supports IPv6, and the lengths in bits of the prefixes allocated in this way.
From: 23.501 5.8.2.2.1 -/
structure AutoconfiguredPrefixes where
  ipv6 : Bool
  lengths : List Nat
deriving DecidableEq
/-- Where IPv6 is supported, the allocation of a prefix of 64 bits through stateless address autoconfiguration is supported. -/
abbrev autoconfigurationIsSupported : Rule AutoconfiguredPrefixes where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["5GC", "UE", "SMF"]
  applies x := x.ipv6 = true
  demands x := 64 ∈ x.lengths
  respected := ⟨true, [64]⟩
  broken := ⟨true, [56]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def autoconfigurationIsSupported.watch : Watch autoconfigurationIsSupported where read := observeStageTwo fun
  | .sharesOutPrefixes v l => [(⟨v, l⟩ : AutoconfiguredPrefixes)]
  | _ => []

/-- An application that the UE associates. The fields are those of `StageTwoNote.placesAnApplication`.
From: 23.503 6.1.2.2.1 -/
structure PlacedApplication where
  offload : Bool := false
  rule : Bool := false
  configured : Bool := false
  refused : Bool := false
  matchAll : Bool := false
  placed : Option PlacedBy
deriving DecidableEq
/-- What the UE has to follow, in this order; `none`: nothing is applicable to the application. -/
def PlacedApplication.due (x : PlacedApplication) : Option PlacedBy :=
  if x.offload then some .outsideConfiguration else if x.rule then some .ruleForTheApplication
  else if x.configured && !x.refused then some .localConfiguration else if x.matchAll then some .ruleThatMatchesAll else none
/-- The UE associates an application with a PDU session as 23.503 6.1.2.2.1 describes: a local configuration that asks for a way outside a PDU session goes first, then a URSP rule for the application, then the other local configurations, and last the URSP rule that matches all, also when the network rejected the PDU session of the local configuration. -/
abbrev applicationIsPlacedInOrder : Rule PlacedApplication where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.due.isSome = true
  demands x := x.placed = x.due
  respected := { rule := true, configured := true, matchAll := true, placed := some .ruleForTheApplication }
  broken := { rule := true, configured := true, matchAll := true, placed := some .localConfiguration }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicationIsPlacedInOrder.watch : Watch applicationIsPlacedInOrder where read := observeStageTwo fun
  | .placesAnApplication o r c n m b => [(⟨o, r, c, n, m, b⟩ : PlacedApplication)]
  | _ => []

/-- A UE IP address that comes from the external data network. `kept`: the SMF keeps its state.
From: 23.501 5.8.2.2.1 -/
structure ExternalAddress where
  kept : Bool
deriving DecidableEq
/-- When the UE IP address comes from the external data network, the SMF keeps the state of this address. -/
abbrev externalAddressHasItsState : Rule ExternalAddress where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies _ := True
  demands x := x.kept = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def externalAddressHasItsState.watch : Watch externalAddressHasItsState where read := observeStageTwo fun
  | .followsAnExternalAddress k => [(⟨k⟩ : ExternalAddress)]
  | _ => []

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def exclusionNeedsTheUe.table : List (Line PlaneDeed PlaneCase) := [(.excludesTheSessionPrefix, [], [.ueSupportsExclusion])]
/-- The SMF does not use prefix exclusion for a UE that has not indicated that it supports it. -/
abbrev exclusionNeedsTheUe : Rule (Conduct PlaneDeed PlaneCase [.excludesTheSessionPrefix]) where
  sources := [⟨"23.501", "5.8.2.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called exclusionNeedsTheUe.table = true
  demands x := x.done = false
  respected := ⟨.excludesTheSessionPrefix, [.delegatedHoldsSessionPrefix], false⟩
  broken := ⟨.excludesTheSessionPrefix, [.delegatedHoldsSessionPrefix], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exclusionNeedsTheUe.watch : Watch exclusionNeedsTheUe where read := planeConducts [.excludesTheSessionPrefix]

/-- Whether the SMF asks the UPF to report the MAC addresses that the UE uses. `ethernet`: the PDU session is of type Ethernet.
From: 23.501 5.8.2.12 -/
structure MacReportsAsked where
  ethernet : Bool
  asks : Bool
deriving DecidableEq
/-- For a PDU session of type Ethernet, the SMF may ask the UPF over N4 to report the MAC addresses that the UE uses as source of its uplink frames. -/
abbrev macReportsMayBeAsked : Rule MacReportsAsked where
  sources := [⟨"23.501", "5.8.2.12"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.ethernet = true
  demands x := x.asks = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macReportsMayBeAsked.watch : Watch macReportsMayBeAsked where read := observeStageTwo fun
  | .setsUpMacReports e a => [(⟨e, a⟩ : MacReportsAsked)]
  | _ => []

/-- The SMF does not ask for these reports for a PDU session of another type. -/
abbrev macReportsAreForEthernet : Rule MacReportsAsked where
  sources := [⟨"23.501", "5.8.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.ethernet = false
  demands x := x.asks = false
  respected := ⟨false, false⟩
  broken := ⟨false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macReportsAreForEthernet.watch : Watch macReportsAreForEthernet where read := observeStageTwo fun
  | .setsUpMacReports e a => [(⟨e, a⟩ : MacReportsAsked)]
  | _ => []

/-! ## Attributes of a FAR -/

/-- A packet to which the UPF applies a FAR with the destination interface "5G VN internal". `session`, `group`: the N4 session of the FAR and its 5G VN group. `next`: the N4 session and the group, in this order, whose active PDRs the UPF then uses for the packet.
From: 23.501 5.8.5.6 -/
structure PacketTurnedInside where
  session : Nat
  group : Nat
  next : Option (List Nat)
deriving DecidableEq
/-- With the destination interface "5G VN internal", the UPF treats the packet as one that has just come in, with the active PDRs of another N4 session of the same 5G VN group. -/
abbrev insidePacketsGoRoundAgain : Rule PacketTurnedInside where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["UPF"]
  applies _ := True
  demands x := ∃ n ∈ x.next, n.length = 2 ∧ n[0]? ≠ some x.session ∧ n[1]? = some x.group
  respected := ⟨1, 7, some [2, 7]⟩
  broken := ⟨1, 7, some [2, 8]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def insidePacketsGoRoundAgain.watch : Watch insidePacketsGoRoundAgain where read := observeStageTwo fun
  | .turnsAPacketInside s g n => [(⟨s, g, n⟩ : PacketTurnedInside)]
  | _ => []

/-- On-path N6 connection information that a FAR brings. `connectUdp`: its signalling method is connect-UDP. `proxy`: the address of the proxy. `connected`: the address with which the UPF establishes a connection.
From: 23.501 5.8.5.6 -/
structure OnPathInformation where
  connectUdp : Bool
  proxy : Nat
  connected : Option Nat
deriving DecidableEq
/-- When a FAR has on-path N6 connection information, the UPF establishes the connection with the proxy that it names, by the signalling method that it names. -/
abbrev onPathConnectionIsMade : Rule OnPathInformation where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.connectUdp = true
  demands x := x.connected = some x.proxy
  respected := ⟨true, 9, some 9⟩
  broken := ⟨true, 9, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onPathConnectionIsMade.watch : Watch onPathConnectionIsMade where read := observeStageTwo fun
  | .meetsOnPathInformation c p a => [(⟨c, p, a⟩ : OnPathInformation)]
  | _ => []

/-- The SMF gives this information only when connect-UDP is used. -/
abbrev onPathInformationIsForConnectUdp : Rule OnPathInformation where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies _ := True
  demands x := x.connectUdp = true
  respected := ⟨true, 9, some 9⟩
  broken := ⟨false, 9, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onPathInformationIsForConnectUdp.watch : Watch onPathInformationIsForConnectUdp where read := observeStageTwo fun
  | .meetsOnPathInformation c p a => [(⟨c, p, a⟩ : OnPathInformation)]
  | _ => []

/-- A header handling action of a FAR. `reporting`: its Header Handling Reporting is "yes". `endpoints`: the notification endpoints named there.
From: 23.501 5.8.5.6 -/
structure HeaderReportsAsked where
  reporting : Bool
  endpoints : List Nat
deriving DecidableEq
/-- A Header Handling Reporting of "yes" names one or more notification endpoints. -/
abbrev headerReportsHaveTheirEndpoints : Rule HeaderReportsAsked where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.reporting = true
  demands x := x.endpoints ≠ []
  respected := ⟨true, [5]⟩
  broken := ⟨true, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerReportsHaveTheirEndpoints.watch : Watch headerReportsHaveTheirEndpoints where read := observeStageTwo fun
  | .asksForHeaderReports r e => [(⟨r, e⟩ : HeaderReportsAsked)]
  | _ => []

/-! ## Reports, PFDs and charging -/

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def everyReportNamesItsSession.table : List (Entry N4Message N4Item N4Case) := [(.sessionReport, [], [], [.has .n4SessionId, .copies .n4SessionId .assignedSessionId])]
/-- Every N4 session report has the N4 Session ID of its session, whatever it reports: usage, inactivity and TSC management information too. -/
abbrev everyReportNamesItsSession : Rule (Writing N4Message N4Item N4Case [.sessionReport]) where
  sources := [⟨"23.502", "4.4.2.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called everyReportNamesItsSession.table = true ∧ x.sent = true
  demands x := x.fits everyReportNamesItsSession.table = true
  respected := ⟨.sessionReport, [.inactivityTimerGiven, .noTransferDuringTimer], [(.assignedSessionId, [11])], [(.n4SessionId, [11])], true⟩
  broken := ⟨.sessionReport, [.inactivityTimerGiven, .noTransferDuringTimer], [(.assignedSessionId, [11])], [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everyReportNamesItsSession.watch : Watch everyReportNamesItsSession where read := n4Writings [.sessionReport]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def firstDownlinkNeedsItsConditions.table : List (Line N4Deed N4Case) := [(.reportsFirstDownlinkOfFlow, [], [.noDownlinkTunnel]), (.reportsFirstDownlinkOfFlow, [], [.upfBuffers])]
/-- The UPF does not report the first downlink packet of a QoS flow while an N3 or N9 tunnel exists for the downlink data, nor when it does not do the buffering itself. -/
abbrev firstDownlinkNeedsItsConditions : Rule (Conduct N4Deed N4Case [.reportsFirstDownlinkOfFlow]) where
  sources := [⟨"23.502", "4.4.2.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called firstDownlinkNeedsItsConditions.table = true
  demands x := x.done = false
  respected := ⟨.reportsFirstDownlinkOfFlow, [.firstDownlinkOfFlow, .upfBuffers], false⟩
  broken := ⟨.reportsFirstDownlinkOfFlow, [.firstDownlinkOfFlow, .upfBuffers], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstDownlinkNeedsItsConditions.watch : Watch firstDownlinkNeedsItsConditions where read := n4Conducts [.reportsFirstDownlinkOfFlow]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def neededPfdsStay.table : List (Line N4Deed N4Case) := [(.removesPfds, [], [.noActiveRule, .pfdUpdateReceived])]
/-- The SMF does not have the PFDs of an Application Identifier removed while an active PCC rule refers to it, whether their caching timer has expired or not. An update from the NEF (PFDF), which may itself take PFDs away, is left aside. -/
abbrev neededPfdsStay : Rule (Conduct N4Deed N4Case [.removesPfds]) where
  sources := [⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called neededPfdsStay.table = true
  demands x := x.done = false
  respected := ⟨.removesPfds, [.cachingTimerExpired], false⟩
  broken := ⟨.removesPfds, [.cachingTimerExpired], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededPfdsStay.watch : Watch neededPfdsStay where read := n4Conducts [.removesPfds]

/-- A Start Pause of Charging indication that the V-SMF sends. `enabled`: the H-SMF had told it that the pause is enabled for this PDU session.
From: 23.502 4.4.4 -/
structure HomePauseAsked where
  enabled : Bool
deriving DecidableEq
/-- The V-SMF sends the Start Pause of Charging indication only for a PDU session for which the H-SMF gave the "PDU Session Charging Pause Enabled" indication. -/
abbrev homePauseNeedsToBeEnabled : Rule HomePauseAsked where
  sources := [⟨"23.502", "4.4.4"⟩]
  strength := .must
  actors := ["V-SMF"]
  applies _ := True
  demands x := x.enabled = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homePauseNeedsToBeEnabled.watch : Watch homePauseNeedsToBeEnabled where read := observeStageTwo fun
  | .hasTheHomeSmfPause e => [(⟨e⟩ : HomePauseAsked)]
  | _ => []

/-! ## Restoration -/

/-- A PFCP Session Report Request that an SMF rejected with "Redirection Requested". `named`: the addresses of the new entity in the response. `again`: the address to which the UPF sends the request again.
From: 23.527 4.4.3.2 -/
structure RedirectedReport where
  named : List Nat
  again : Option Nat
deriving DecidableEq
/-- After the cause "Redirection Requested", the UPF sends a PFCP Session Report Request to the new PFCP entity named in the response. -/
abbrev redirectedReportIsSentAgain : Rule RedirectedReport where
  sources := [⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.named ≠ []
  demands x := ∃ a ∈ x.again, a ∈ x.named
  respected := ⟨[3], some 3⟩
  broken := ⟨[3], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectedReportIsSentAgain.watch : Watch redirectedReportIsSentAgain where read := observeStageTwo fun
  | .turnsToTheNewSmf n a => [(⟨n, a⟩ : RedirectedReport)]
  | _ => []

/-- The end of a release of the resources of a PDU session in the 5G-AN. `commanded`: the AMF had sent a PDU Session Resource Release Command. `told`: the release is acknowledged to the SMF.
From: 23.527 5.3.2.1 -/
structure ReleaseInTheAccess where
  commanded : Bool
  told : Bool
deriving DecidableEq
/-- When the AMF sent the 5G-AN a PDU Session Resource Release Command, it acknowledges to the SMF that the resources of the PDU session are released. -/
abbrev releaseIsAcknowledgedToTheSmf : Rule ReleaseInTheAccess where
  sources := [⟨"23.527", "5.3.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.commanded = true
  demands x := x.told = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseIsAcknowledgedToTheSmf.watch : Watch releaseIsAcknowledgedToTheSmf where read := observeStageTwo fun
  | .endsAReleaseOfAn c t => [(⟨c, t⟩ : ReleaseInTheAccess)]
  | _ => []

/-- An invocation of an NF service that calls back. `inSet`: the consumer is in an NF set or NF service set. `context`: it creates a session context for the callback, `bound`: bound to the set, `shared`: with data that all the instances of the set share.
From: 23.527 6.6.1 -/
structure CallbackInvocation where
  inSet : Bool
  context : Bool
  bound : Bool
  shared : Bool
deriving DecidableEq
/-- A consumer in an NF set or NF service set may create, when it invokes a service, a session context for the callback that is bound to the set, its data shared by all the instances of the set. -/
abbrev callbackContextMayBeOfTheSet : Rule CallbackInvocation where
  sources := [⟨"23.527", "6.6.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.inSet = true
  demands x := x.context = true ∧ x.bound = true ∧ x.shared = true
  respected := ⟨true, true, true, true⟩
  broken := ⟨true, false, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackContextMayBeOfTheSet.watch : Watch callbackContextMayBeOfTheSet where read := observeStageTwo fun
  | .invokesWithCallback i c b s => [(⟨i, c, b, s⟩ : CallbackInvocation)]
  | _ => []

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def resynchronizationIsSpread.table : List (Line RestoringDeed RestoringCase) := [(.spreadsTheRestoration, [.resynchronizing], [.restorationForOneUe])]
/-- The UDR consumers and the UDM consumers choose the moments of their resynchronization procedures so that they do not congest the system, with a time-based indication or without. A restoration asked for an individual UE is left aside: it should be done at once, see `oneUeShouldBeRestoredAtOnce`. -/
abbrev resynchronizationIsSpread : Rule (Conduct RestoringDeed RestoringCase [.spreadsTheRestoration]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["PCF", "NEF", "UDM", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called resynchronizationIsSpread.table = true
  demands x := x.done = true
  respected := ⟨.spreadsTheRestoration, [.resynchronizing], true⟩
  broken := ⟨.spreadsTheRestoration, [.resynchronizing], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resynchronizationIsSpread.watch : Watch resynchronizationIsSpread where read := restoringConducts [.spreadsTheRestoration]

/-- A request to an NG-RAN to stop the reports of the timing synchronization status for a TSCTSF that failed. `reported`: the AMF receives from this NG-RAN reports meant for this TSCTSF.
From: 23.527 9.4 -/
structure TssReportsStopped where
  reported : Bool
deriving DecidableEq
/-- The AMF asks an NG-RAN to stop these reports on behalf of the failed TSCTSF only if it receives from it reports meant for this TSCTSF. -/
abbrev tssStopGoesWhereReportsComeFrom : Rule TssReportsStopped where
  sources := [⟨"23.527", "9.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies _ := True
  demands x := x.reported = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tssStopGoesWhereReportsComeFrom.watch : Watch tssStopGoesWhereReportsComeFrom where read := observeStageTwo fun
  | .hasTssReportsStopped r => [(⟨r⟩ : TssReportsStopped)]
  | _ => []

/-! ## What a node says besides -/

/-- What a node says that it did, for the rules below. A vocabulary apart from `StageTwoNote`, so that the rules on that one keep their meaning.
Differs: FiveG.UserPlane.StageTwoNote, which has other acts
From: 23.501 5.8.2.2.1, 23.501 5.8.5.6, 23.527 4.4.3.2 -/
inductive StageTwoDetail where
  /-- The SMF itself allocates the UE IP address of a PDU session from a pool. `anchor`: the UPF selected as PDU Session Anchor; `poolOf`: the UPFs to which this pool corresponds. -/
  | takesFromAPool (anchor : Nat) (poolOf : List Nat)
  /-- The SMF gives a FAR whose action is to buffer or to drop packets. `drops`: the action is to drop, otherwise it is to buffer; `discarded`: this act is about the notification of a discarded packet, otherwise about that of the first one buffered; `asked`: the FAR asks for this notification. -/
  | givesAnAction (drops : Bool) (discarded : Bool) (asked : Bool)
  /-- The SMF puts in a FAR a list of transport level marking values by PDU Set Importance. `downlink`: the FAR is for the downlink direction. -/
  | listsMarkings (downlink : Bool)
  /-- The SMF asks in a FAR for reports of a header handling action, and can put there what makes the signalling less. `once`: this act is about the One time Report indication, otherwise about the Reporting suggestion information; `included`: it is there. -/
  | limitsHeaderReports (once : Bool) (included : Bool)
  /-- The UPF moves a PFCP session from the PFCP entity of the SMF that serves it to another entity, in a network that uses the MPAS or SSET procedure for a set of SMFs. `silent`: the serving entity has not responded for the time configured; `errorIndication`: the SMF answered data on the N4-u tunnel of the session with a GTP-U Error Indication; `told`: an SMF of the set told the UPF to move it; `redirected`: the SMF rejected a request about it with "Redirection Requested"; `inSet`: the new entity is one of the same SMF or of another SMF of the set. -/
  | movesASession (silent : Bool) (errorIndication : Bool) (told : Bool) (redirected : Bool) (inSet : Bool)
deriving DecidableEq
instance : Said StageTwoDetail where
  words
    | .takesFromAPool .. => "Stage two detail: takes an address from a pool"
    | .givesAnAction .. => "Stage two detail: gives an action with a notification"
    | .listsMarkings .. => "Stage two detail: lists marking values by importance"
    | .limitsHeaderReports .. => "Stage two detail: limits the reports of header handling"
    | .movesASession .. => "Stage two detail: moves a session to another entity"
  data
    | .takesFromAPool a0 a1 => join [pack a0, pack a1]
    | .givesAnAction a0 a1 a2 => join [pack a0, pack a1, pack a2]
    | .listsMarkings a0 => join [pack a0]
    | .limitsHeaderReports a0 a1 => join [pack a0, pack a1]
    | .movesASession a0 a1 a2 a3 a4 => join [pack a0, pack a1, pack a2, pack a3, pack a4]
  ofWords w o := let l := partsOf o; match w with
    | "Stage two detail: takes an address from a pool" => some (.takesFromAPool (part l 0) (part l 1))
    | "Stage two detail: gives an action with a notification" => some (.givesAnAction (part l 0) (part l 1) (part l 2))
    | "Stage two detail: lists marking values by importance" => some (.listsMarkings (part l 0))
    | "Stage two detail: limits the reports of header handling" => some (.limitsHeaderReports (part l 0) (part l 1))
    | "Stage two detail: moves a session to another entity" => some (.movesASession (part l 0) (part l 1) (part l 2) (part l 3) (part l 4))
    | _ => none
/-- The event in which `node` says this. The time is the number. -/
def stageTwoDetails (node : String) (a : StageTwoDetail) (n : Nat) : Event := FiveG.Gtpu.say n n node a
/-- What `f` finds in each of these acts, with the number of the event. -/
def observeStageTwoDetails {α : Type} (f : StageTwoDetail → List α) (es : List Event) : List (Nat × α) := es.flatMap fun
  | .inside n _ _ what data => match (Said.ofWords what data : Option StageTwoDetail) with
    | some a => (f a).map (n, ·)
    | none => []
  | .packet _ => []

/-! ## Addresses, FARs, PFDs and moves again -/

/-- A pool from which the SMF allocates a UE IP address. The fields are those of `StageTwoDetail.takesFromAPool`.
From: 23.501 5.8.2.2.1 -/
structure PoolUsed where
  anchor : Nat
  poolOf : List Nat
deriving DecidableEq
/-- When the SMF allocates the UE IP address itself, it takes it from a pool that corresponds to the UPF selected as PDU Session Anchor. -/
abbrev poolIsThatOfTheAnchor : Rule PoolUsed where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies _ := True
  demands x := x.anchor ∈ x.poolOf
  respected := ⟨1, [1]⟩
  broken := ⟨1, [2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def poolIsThatOfTheAnchor.watch : Watch poolIsThatOfTheAnchor where read := observeStageTwoDetails fun
  | .takesFromAPool a p => [(⟨a, p⟩ : PoolUsed)]
  | _ => []

/-- A notification that a FAR to buffer or to drop packets can ask for. The fields are those of `StageTwoDetail.givesAnAction`.
From: 23.501 5.8.5.6 -/
structure ActionNotice where
  drops : Bool
  discarded : Bool
  asked : Bool
deriving DecidableEq
/-- With an action to buffer, the FAR may also ask for a notification of the first packet buffered, of the first one discarded, or of both; with an action to drop, for one of the packet discarded. -/
abbrev actionMayAskForANotice : Rule ActionNotice where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.drops = false ∨ x.discarded = true
  demands x := x.asked = true
  respected := ⟨false, false, true⟩
  broken := ⟨false, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actionMayAskForANotice.watch : Watch actionMayAskForANotice where read := observeStageTwoDetails fun
  | .givesAnAction d c a => [(⟨d, c, a⟩ : ActionNotice)]
  | _ => []

/-- A list of transport level marking values by PDU Set Importance in a FAR. `downlink`: the FAR is for the downlink direction.
From: 23.501 5.8.5.6 -/
structure MarkingList where
  downlink : Bool
deriving DecidableEq
/-- A FAR has a list of transport level marking values by PDU Set Importance only for the downlink direction. For the uplink the attribute has its two other forms: a value, or the indication to derive it from the incoming packet. -/
abbrev markingListIsForDownlink : Rule MarkingList where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies _ := True
  demands x := x.downlink = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingListIsForDownlink.watch : Watch markingListIsForDownlink where read := observeStageTwoDetails fun
  | .listsMarkings d => [(⟨d⟩ : MarkingList)]
  | _ => []

/-- What a Header Handling Reporting can include to make the signalling less. The fields are those of `StageTwoDetail.limitsHeaderReports`.
From: 23.501 5.8.5.6 -/
structure HeaderReportLimit where
  once : Bool
  included : Bool
deriving DecidableEq
/-- To make the signalling less, a Header Handling Reporting may include Reporting suggestion information, and it may include the One time Report indication. -/
abbrev headerReportsMayBeLimited : Rule HeaderReportLimit where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .may
  actors := ["SMF"]
  applies _ := True
  demands x := x.included = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerReportsMayBeLimited.watch : Watch headerReportsMayBeLimited where read := observeStageTwoDetails fun
  | .limitsHeaderReports c i => [(⟨c, i⟩ : HeaderReportLimit)]
  | _ => []

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pfdsStayUntilTheirTimerExpires.table : List (Line N4Deed N4Case) := [(.removesPfds, [.noActiveRule], [.cachingTimerExpired, .pfdUpdateReceived])]
/-- Also when no active PCC rule refers to the Application Identifier any more, the SMF does not have its PFDs removed as long as their caching timer runs: the clause counts the cases that lead to a removal, and the end of this timer is the one for PFDs without a rule. An update from the NEF (PFDF), another of these cases, is left aside. -/
abbrev pfdsStayUntilTheirTimerExpires : Rule (Conduct N4Deed N4Case [.removesPfds]) where
  sources := [⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called pfdsStayUntilTheirTimerExpires.table = true
  demands x := x.done = false
  respected := ⟨.removesPfds, [.noActiveRule], false⟩
  broken := ⟨.removesPfds, [.noActiveRule], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdsStayUntilTheirTimerExpires.watch : Watch pfdsStayUntilTheirTimerExpires where read := n4Conducts [.removesPfds]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pfdUpdateNeedsAnActiveRule.table : List (Line N4Deed N4Case) := [(.passesPfdUpdate, [.pfdUpdateReceived], [.activeRuleInUpf])]
/-- The SMF does not pass an update of the PFDs of an Application Identifier on to a UPF that has no active PCC rule for it any more. -/
abbrev pfdUpdateNeedsAnActiveRule : Rule (Conduct N4Deed N4Case [.passesPfdUpdate]) where
  sources := [⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called pfdUpdateNeedsAnActiveRule.table = true
  demands x := x.done = false
  respected := ⟨.passesPfdUpdate, [.pfdUpdateReceived], false⟩
  broken := ⟨.passesPfdUpdate, [.pfdUpdateReceived], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdUpdateNeedsAnActiveRule.watch : Watch pfdUpdateNeedsAnActiveRule where read := n4Conducts [.passesPfdUpdate]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pauseNeedsItsTrigger.table : List (Line N4Deed N4Case) := [(.pausesCharging, [], [.pauseTriggerMet])]
/-- The SMF does not pause the charging of a PDU session when the trigger that the operator policies set for it is not met. What the H-SMF does on a Start Pause of Charging indication is another deed. -/
abbrev pauseNeedsItsTrigger : Rule (Conduct N4Deed N4Case [.pausesCharging]) where
  sources := [⟨"23.502", "4.4.4"⟩]
  strength := .must
  actors := ["SMF", "V-SMF"]
  applies x := x.called pauseNeedsItsTrigger.table = true
  demands x := x.done = false
  respected := ⟨.pausesCharging, [], false⟩
  broken := ⟨.pausesCharging, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pauseNeedsItsTrigger.watch : Watch pauseNeedsItsTrigger where read := n4Conducts [.pausesCharging]

/-- A PFCP session that the UPF moves to another PFCP entity. The fields are those of `StageTwoDetail.movesASession`.
From: 23.527 4.4.3.2 -/
structure SessionMoved where
  silent : Bool := false
  errorIndication : Bool := false
  told : Bool := false
  redirected : Bool := false
  inSet : Bool := true
deriving DecidableEq
/-- The UPF moves a PFCP session away from the PFCP entity that serves it only when this one has not responded for the time configured or when an SMF of the set tells it to move the session. 29.244 5.22, to which the clause refers for the procedure, adds two occasions, which are left open here: a GTP-U Error Indication of the SMF on the N4-u tunnel of the session, and a redirection. -/
abbrev sessionMovesOnlyWithAReason : Rule SessionMoved where
  sources := [⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.errorIndication = false ∧ x.redirected = false
  demands x := x.silent = true ∨ x.told = true
  respected := { silent := true }
  broken := { }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMovesOnlyWithAReason.watch : Watch sessionMovesOnlyWithAReason where read := observeStageTwoDetails fun
  | .movesASession s e t r i => [(⟨s, e, t, r, i⟩ : SessionMoved)]
  | _ => []

/-- The entity to which the UPF moves a PFCP session is another one of the same SMF or one of another SMF of the same set. -/
abbrev sessionStaysInTheSet : Rule SessionMoved where
  sources := [⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies _ := True
  demands x := x.inSet = true
  respected := { silent := true }
  broken := { silent := true, inSet := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionStaysInTheSet.watch : Watch sessionStaysInTheSet where read := observeStageTwoDetails fun
  | .movesASession s e t r i => [(⟨s, e, t, r, i⟩ : SessionMoved)]
  | _ => []

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def udmNotifiesConsumersOfItsPlmn.table : List (Line RestoringDeed RestoringCase) := [(.notifiesConsumersOfPlmn, [.restorationNotified], [])]
/-- A UDM that the UDR notified forwards the notification to the UDM consumers of its PLMN, at the callback URI that it finds with the NRF in their NF profiles. The general clause, 6.7.1, has this as an option: the difference is in the list of problems. -/
abbrev udmNotifiesConsumersOfItsPlmn : Rule (Conduct RestoringDeed RestoringCase [.notifiesConsumersOfPlmn]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.called udmNotifiesConsumersOfItsPlmn.table = true
  demands x := x.done = true
  respected := ⟨.notifiesConsumersOfPlmn, [.restorationNotified], true⟩
  broken := ⟨.notifiesConsumersOfPlmn, [.restorationNotified], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmNotifiesConsumersOfItsPlmn.watch : Watch udmNotifiesConsumersOfItsPlmn where read := restoringConducts [.notifiesConsumersOfPlmn]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def udmMayUseOwnCallbacksAndSteps.table : List (Line RestoringDeed RestoringCase) := [(.notifiesRegisteredCallbacks, [.restorationNotified, .callbackRegistered], []), (.restoresInSteps, [.restorationNotified, .amfAndExposureDataAffected], [])]
/-- In the procedure, the UDM may also notify consumers, those of other PLMNs above all, at the callback URI that they gave when they registered and that it stored. It may restore the AMF data of a UE before its Event Exposure data. -/
abbrev udmMayUseOwnCallbacksAndSteps : Rule (Conduct RestoringDeed RestoringCase [.notifiesRegisteredCallbacks, .restoresInSteps]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.called udmMayUseOwnCallbacksAndSteps.table = true
  demands x := x.done = true
  respected := ⟨.notifiesRegisteredCallbacks, [.restorationNotified, .callbackRegistered], true⟩
  broken := ⟨.notifiesRegisteredCallbacks, [.restorationNotified, .callbackRegistered], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayUseOwnCallbacksAndSteps.watch : Watch udmMayUseOwnCallbacksAndSteps where read := restoringConducts [.notifiesRegisteredCallbacks, .restoresInSteps]

/-! ## The subjects -/

/-- Each rule on 23.501 meets each of its cases once, and is followed. -/
def stageTwoCourse1 : List Event := [
  stageTwoSays "5gc" (.sharesOutPrefixes true [64]) 1,
  stageTwoSays "ue" (.placesAnApplication true true true false true (some .outsideConfiguration)) 2,
  stageTwoSays "ue" (.placesAnApplication false true true false true (some .ruleForTheApplication)) 3,
  stageTwoSays "ue" (.placesAnApplication false false true false true (some .localConfiguration)) 4,
  stageTwoSays "ue" (.placesAnApplication false false true true true (some .ruleThatMatchesAll)) 5,
  stageTwoSays "ue" (.placesAnApplication false false false false true (some .ruleThatMatchesAll)) 6,
  stageTwoSays "smf" (.followsAnExternalAddress true) 7,
  planeSays 8 "smf" .excludesTheSessionPrefix [.delegatedHoldsSessionPrefix] false,
  stageTwoSays "smf" (.setsUpMacReports true true) 9,
  stageTwoSays "smf" (.setsUpMacReports false false) 10,
  stageTwoSays "upf" (.turnsAPacketInside 1 7 (some [2, 7])) 11,
  stageTwoSays "upf" (.meetsOnPathInformation true 9 (some 9)) 12,
  stageTwoSays "smf" (.asksForHeaderReports true [5]) 13]

def stageTwoSubject1 : Subject where
  title := "23.501: what single clauses on the user plane ask besides (2)"
  members := [⟨autoconfigurationIsSupported.watch⟩, ⟨applicationIsPlacedInOrder.watch⟩, ⟨externalAddressHasItsState.watch⟩, ⟨exclusionNeedsTheUe.watch⟩, ⟨macReportsMayBeAsked.watch⟩, ⟨macReportsAreForEthernet.watch⟩,
    ⟨insidePacketsGoRoundAgain.watch⟩, ⟨onPathConnectionIsMade.watch⟩, ⟨onPathInformationIsForConnectUdp.watch⟩, ⟨headerReportsHaveTheirEndpoints.watch⟩]
  scenario := stageTwoCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule on 23.502 and 23.527 meets each of its cases once, and is followed. -/
def stageTwoCourse2 : List Event := [
  n4Writes 1 "upf" .sessionReport [.inactivityTimerGiven, .noTransferDuringTimer] [(.assignedSessionId, [11])] [(.n4SessionId, [11])] true,
  n4Says 2 "upf" .reportsFirstDownlinkOfFlow [.firstDownlinkOfFlow, .upfBuffers] false,
  n4Says 3 "upf" .reportsFirstDownlinkOfFlow [.firstDownlinkOfFlow, .noDownlinkTunnel] false,
  n4Says 4 "smf" .removesPfds [.cachingTimerExpired] false,
  stageTwoSays "v-smf" (.hasTheHomeSmfPause true) 5,
  stageTwoSays "upf" (.turnsToTheNewSmf [3] (some 3)) 6,
  stageTwoSays "amf" (.endsAReleaseOfAn true true) 7,
  stageTwoSays "nf-service-consumer" (.invokesWithCallback true true true true) 8,
  restoringSays 9 "amf" .spreadsTheRestoration [.resynchronizing] true,
  stageTwoSays "amf" (.hasTssReportsStopped true) 10]

def stageTwoSubject2 : Subject where
  title := "23.502 and 23.527: what single clauses on the user plane ask besides"
  members := [⟨everyReportNamesItsSession.watch⟩, ⟨firstDownlinkNeedsItsConditions.watch⟩, ⟨neededPfdsStay.watch⟩, ⟨homePauseNeedsToBeEnabled.watch⟩, ⟨redirectedReportIsSentAgain.watch⟩,
    ⟨releaseIsAcknowledgedToTheSmf.watch⟩, ⟨callbackContextMayBeOfTheSet.watch⟩, ⟨resynchronizationIsSpread.watch⟩, ⟨tssStopGoesWhereReportsComeFrom.watch⟩]
  scenario := stageTwoCourse2
  together := Or.inr (by decide +kernel)

/-- Each rule of the second part meets each of its cases once, and is followed. -/
def stageTwoCourse3 : List Event := [
  stageTwoDetails "smf" (.takesFromAPool 1 [1, 2]) 1,
  stageTwoDetails "smf" (.givesAnAction false false true) 2, stageTwoDetails "smf" (.givesAnAction false true true) 3, stageTwoDetails "smf" (.givesAnAction true true true) 4,
  stageTwoDetails "smf" (.listsMarkings true) 5,
  stageTwoDetails "smf" (.limitsHeaderReports false true) 6, stageTwoDetails "smf" (.limitsHeaderReports true true) 7,
  n4Says 8 "smf" .removesPfds [.noActiveRule] false,
  n4Says 9 "smf" .passesPfdUpdate [.pfdUpdateReceived] false,
  n4Says 10 "smf" .pausesCharging [] false,
  stageTwoDetails "upf" (.movesASession true false false false true) 11, stageTwoDetails "upf" (.movesASession false false true false true) 12,
  stageTwoDetails "upf" (.movesASession false true false false true) 13, stageTwoDetails "upf" (.movesASession false false false true true) 14,
  restoringSays 15 "udm" .notifiesConsumersOfPlmn [.restorationNotified] true,
  restoringSays 16 "udm" .notifiesRegisteredCallbacks [.restorationNotified, .callbackRegistered] true,
  restoringSays 17 "udm" .restoresInSteps [.restorationNotified, .amfAndExposureDataAffected] true]

def stageTwoSubject3 : Subject where
  title := "23.501, 23.502 and 23.527: what single clauses on the user plane ask besides (3)"
  members := [⟨poolIsThatOfTheAnchor.watch⟩, ⟨actionMayAskForANotice.watch⟩, ⟨markingListIsForDownlink.watch⟩, ⟨headerReportsMayBeLimited.watch⟩, ⟨pfdsStayUntilTheirTimerExpires.watch⟩, ⟨pfdUpdateNeedsAnActiveRule.watch⟩,
    ⟨pauseNeedsItsTrigger.watch⟩, ⟨sessionMovesOnlyWithAReason.watch⟩, ⟨sessionStaysInTheSet.watch⟩, ⟨udmNotifiesConsumersOfItsPlmn.watch⟩, ⟨udmMayUseOwnCallbacksAndSteps.watch⟩]
  scenario := stageTwoCourse3
  together := Or.inr (by decide +kernel)

/-! ## Pairs -/

theorem neededPfdsStay_pfdsStayUntilTheirTimerExpires : Apart neededPfdsStay pfdsStayUntilTheirTimerExpires := ⟨fun x ha hb => Conduct.apart (a := neededPfdsStay.table) (b := pfdsStayUntilTheirTimerExpires.table) (by decide +kernel) x ha hb⟩
theorem expiredPfdsAreRemoved_pfdsStayUntilTheirTimerExpires : Apart expiredPfdsAreRemoved pfdsStayUntilTheirTimerExpires := ⟨fun x ha hb => Conduct.apart (a := expiredPfdsAreRemoved.table) (b := pfdsStayUntilTheirTimerExpires.table) (by decide +kernel) x ha hb⟩

theorem expiredPfdsAreRemoved_neededPfdsStay : Apart expiredPfdsAreRemoved neededPfdsStay := ⟨fun x ha hb => Conduct.apart (a := expiredPfdsAreRemoved.table) (b := neededPfdsStay.table) (by decide +kernel) x ha hb⟩
theorem macReportsAreForEthernet_macReportsMayBeAsked : Apart macReportsAreForEthernet macReportsMayBeAsked := ⟨fun x h k => by simp_all⟩

end FiveG.UserPlane
