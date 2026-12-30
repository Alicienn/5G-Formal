import FiveG.Pfcp.ControlInformation

/-! The features that a UP function announces, and the PFDs that a CP function provisions in it (29.244 6.2.5). Its messages are in `NodeTables.lean`, its responses in `NodeExchanges.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-! ## The request -/

/-- The PFDs of an Application ID in a list; `[]` when it has none. -/
def pfdsOf (l : List PfdSet) (application : Octets) : List Octets := (l.filter (·.application == application)).flatMap (·.pfds)
def applicationsIn (l : List PfdSet) : List Octets := l.map (·.application)
/-- The Application ID's PFDs of a PFD Management Request. -/
def Message.pfdSets (m : Message) : List PfdSet := (m.all.contents 58).map fun o => let l := elementsOf o; ⟨(l.first 24).getD [], l.contents 59⟩

/-- The PFDs that a CP function has to provision, and those that its request has.
From: 29.244 6.2.5.2 -/
structure PfdRequest where
  wanted : List PfdSet
  sent : List PfdSet
deriving DecidableEq
def pfdRequests (s : PfcpStep) : List PfdRequest := match s.happens with
  | .passes m _ => if m.message.is .pfdManagementRequest then (s.before.node m.source).wanted.toList.map fun w => ⟨w, m.message.pfdSets⟩ else []
  | _ => []

/-- The PFD Management Request has, for each Application ID, the full set of PFDs to provision. -/
abbrev requestHasTheFullSet : Rule PfdRequest where
  sources := [⟨"29.244", "6.2.5.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := ∀ a ∈ applicationsIn x.wanted ++ applicationsIn x.sent, a ∈ applicationsIn x.sent ∧ pfdsOf x.sent a = pfdsOf x.wanted a
  respected := ⟨[⟨[1], [[7], [8]]⟩], [⟨[1], [[7], [8]]⟩]⟩
  broken := ⟨[⟨[1], [[7], [8]]⟩], [⟨[1], [[7]]⟩]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestHasTheFullSet.watch : Watch requestHasTheFullSet where read := observe pfdRequests

/-- Whether a UP function supports something, and whether it sets the flag for it in the UP Function Features of an association setup.
From: 29.244 6.2.5.1, 29.244 5.15, 29.244 5.15A.1, 29.244 5.21.1, 29.244 5.2.4.1, 29.244 5.4.7, 29.244 5.4.8, 29.244 5.13.6, 29.244 5.20.1, 29.244 5.24.3 -/
structure FeatureFlag where
  feature : UpFeature
  supported : Bool
  announced : Bool
deriving DecidableEq
/-- The capabilities that the text ties to a flag: PFDM, TRACE, ULM, UEIP, EDBNC, TREU, TRST, AFSFC and ETHAR; MPTCP, ATSSS-LL, MPQUIC-UDP, MPQUIC-IP, MPQUIC-E, RESPS, RTTL, QFQM, GPQM, DRTSC, CN-TL and DDDS; UPBER, IPREP, DNSTS, DRQOS, UN6DM, MBSCH, PSUPRM, EML4S, PDUSM, DYNTR, MUXMF, MOQ, CONUDP, UDPOPT, QMCON, QMDRM, QMABR, UPSBIES. -/
def announcedCapabilities : List (Capability × UpFeature) := [(.pfdManagement, .pfdManagement), (.trace, .trace), (.ueMeasurements, .ueMeasurements), (.addressesByUp, .addressAllocation),
  (.extendedNotification, .extendedNotification), (.redirectionByUp, .redirection), (.trafficSteering, .trafficSteering), (.steeringMetadata, .serviceChaining), (.anchorRelocation, .anchorRelocation),
  (.mptcpSteering, .mptcp), (.lowLayerSteering, .lowLayerSteering), (.mpquicUdpSteering, .mpquicUdp), (.mpquicIpSteering, .mpquicIp), (.mpquicEthernetSteering, .mpquicEthernet), (.sessionRestoration, .sessionRestoration), (.redundantTransport, .redundantTransport), (.flowMonitoring, .qosFlowMonitoring), (.pathMonitoring, .pathMonitoring), (.directTscReporting, .directTscReporting), (.tsnTalker, .tsnTalker), (.deliveryStatus, .dropNotification),
  (.relocationBuffering, .relocationBuffering), (.addressReplacement, .addressReplacement), (.dnsSteering, .dnsSteering), (.directReporting, .directReporting), (.n6DelayMeasurement, .n6DelayMeasurement), (.mbsCharging, .mbsCharging), (.perSliceResources, .perSliceResources), (.l4sMarking, .l4sMarking), (.pduSetMarking, .pduSets), (.dynamicTraffic, .dynamicTraffic), (.multiplexedMedia, .multiplexedMedia), (.moqRelay, .moqRelay), (.connectUdp, .connectUdp), (.udpOption, .udpOption), (.congestionMonitoring, .congestionMonitoring), (.rateMonitoring, .rateMonitoring), (.bitrateMonitoring, .bitrateMonitoring), (.eventSubscription, .eventSubscription)]
/-- The UP Function Features of a message that sets up an association. -/
def featuresToldBy (s : PfcpNet) (m : Travelling) : Option Octets :=
  if s.side m.source m.target != some .up || !(m.message.is .associationSetupRequest || m.message.is .associationSetupResponse && m.message.accepts) then none else some ((m.message.element 43).getD [])
def featureFlags (s : PfcpStep) : List FeatureFlag := match s.happens with
  | .passes m _ => match featuresToldBy s.before m with
    | some o => announcedCapabilities.filterMap fun (c, f) => ((s.before.node m.source).supportSaid c).map fun b => ⟨f, b, upHas o f⟩
    | none => []
  | _ => []

/-- A UP function that supports the PFD Management procedure, Trace, UE level measurements, the allocation of UE IP addresses, the Extended DL Buffering Notification Control, the enforcement of traffic redirection, Traffic Steering, Traffic Steering with Metadata, the relocation of the Ethernet PDU session anchor, a steering functionality of ATSSS, the restoration of the sessions of an FQ-CSID, a Group Id or an address, redundant transmission at the transport layer, the monitoring of the packet delay per QoS flow or per GTP-U path, the direct reporting of TSC management information events, the TSN talker and listener, or the downlink data delivery status sets the flag for it: PFDM, TRACE, ULM, UEIP, EDBNC, TREU, TRST, AFSFC, ETHAR, MPTCP, ATSSS-LL, MPQUIC-UDP, MPQUIC-IP, MPQUIC-E, RESPS, RTTL, QFQM, GPQM, DRTSC, CN-TL, DDDS. The same holds for buffering uplink packets while an edge application server is relocated, UPBER; replacing the IP addresses and ports of the inner packet, IPREP; steering DNS traffic by the domain that a query asks for, DNSTS; reporting QoS monitoring events directly to a consumer, DRQOS; measuring and reporting the N6 delay, UN6DM; MBS charging, MBSCH; allocating resources by Network Instance and S-NSSAI, when the operator has also configured the UP function to do so, PSUPRM; ECN marking for L4S, EML4S; PDU Set based Handling, PDUSM; dynamically changing traffic characteristics, DYNTR; telling multiplexed media flows apart, MUXMF; the MoQ relay, MOQ; media related information over N6 with connect-UDP, CONUDP; media related information over N6 in UDP options, UDPOPT; monitoring the congestion of a QoS flow, QMCON; monitoring the data rate of a QoS flow, QMDRM; monitoring the available bitrate of a QoS flow, QMABR; subscription to its events over its service based interface, UPSBIES. One that does not support the feature leaves the flag at 0. -/
abbrev supportIsAnnounced : Rule FeatureFlag where
  sources := [⟨"29.244", "6.2.5.1"⟩, ⟨"29.244", "5.15"⟩, ⟨"29.244", "5.15A.1"⟩, ⟨"29.244", "5.21.1"⟩, ⟨"29.244", "5.2.4.1"⟩, ⟨"29.244", "5.4.7"⟩, ⟨"29.244", "5.4.8"⟩, ⟨"29.244", "5.13.6"⟩, ⟨"29.244", "5.20.1"⟩, ⟨"29.244", "5.22.4"⟩, ⟨"29.244", "5.24.3"⟩, ⟨"29.244", "5.24.4.1"⟩, ⟨"29.244", "5.24.5.1"⟩, ⟨"29.244", "5.26.3.2"⟩, ⟨"29.244", "5.26A.1"⟩, ⟨"29.244", "5.28.1"⟩, ⟨"29.244", "5.32.3"⟩, ⟨"29.244", "5.33.3"⟩, ⟨"29.244", "5.33.4"⟩, ⟨"29.244", "5.33.5"⟩, ⟨"29.244", "5.33.8.1"⟩, ⟨"29.244", "5.34.2.5"⟩, ⟨"29.244", "5.35.1"⟩, ⟨"29.244", "5.38.1"⟩, ⟨"29.244", "5.38.3"⟩, ⟨"29.244", "5.38.5.1"⟩, ⟨"29.244", "5.38.6"⟩, ⟨"29.244", "5.38.7.2"⟩, ⟨"29.244", "5.38.7.3"⟩, ⟨"29.244", "5.38.7.4"⟩, ⟨"29.244", "5.39.3.3"⟩, ⟨"29.244", "5.39.3.4"⟩, ⟨"29.244", "5.39.3.5"⟩, ⟨"29.244", "5.40"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.feature ∈ announcedCapabilities.map (·.2)
  demands x := x.announced = x.supported
  respected := ⟨.pfdManagement, true, true⟩
  broken := ⟨.pfdManagement, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportIsAnnounced.watch : Watch supportIsAnnounced where read := observe featureFlags

/-- The UP Function Features of a UP function that sets up an association, or accepts one. `interfaces`: the reference points between the two nodes.
From: 29.244 5.3.2, 29.244 5.5.1, 29.244 5.15A.1, 29.244 5.21.1 -/
structure FeaturesTold where
  interfaces : List Interface
  features : Octets
deriving DecidableEq
def featuresTold (s : PfcpStep) : List FeaturesTold := match s.happens with
  | .passes m _ => (featuresToldBy s.before m).toList.map fun o => ⟨s.before.interfaces m.source m.target, o⟩
  | _ => []

/-- Every UP function sets FTUP, for the allocation of F-TEIDs, and EMPU, for the construction of End Marker packets, over Sxa, Sxb and N4, where these flags exist. -/
abbrev mandatoryFlagsAreSet : Rule FeaturesTold where
  sources := [⟨"29.244", "5.3.2"⟩, ⟨"29.244", "5.5.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := ∃ i ∈ x.interfaces, i ∈ [.sxa, .sxb, .n4]
  demands x := upHas x.features .fteidAllocation = true ∧ upHas x.features .endMarkers = true
  respected := ⟨[.n4], [0x10, 1]⟩
  broken := ⟨[.n4], [0x10]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryFlagsAreSet.watch : Watch mandatoryFlagsAreSet where read := observe featuresTold

/-- A UP function that sets ULM also sets QFQM, for the monitoring of the packet delay of a QoS flow; a UPF that sets SSET or MPAS also sets UEIP, since it has to support the allocation of UE IP addresses. -/
abbrev featuresGoTogether : Rule FeaturesTold where
  sources := [⟨"29.244", "5.15A.1"⟩, ⟨"29.244", "5.21.1"⟩, ⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := .n4 ∈ x.interfaces ∧ (upHas x.features .ueMeasurements = true ∨ upHas x.features .smfSetSessions = true ∨ upHas x.features .smfSetAssociations = true)
  demands x :=
    (upHas x.features .ueMeasurements = true → upHas x.features .qosFlowMonitoring = true) ∧ (upHas x.features .smfSetSessions = true ∨ upHas x.features .smfSetAssociations = true → upHas x.features .addressAllocation = true)
  respected := ⟨[.n4], [0x10, 1, 0x0c, 0, 2, 0, 0, 0, 0, 0, 4]⟩
  broken := ⟨[.n4], [0x10, 1, 0x0c, 0, 0, 0, 0, 0, 0, 0, 4]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresGoTogether.watch : Watch featuresGoTogether where read := observe featuresTold

/-! ## What the UP function does with it -/

/-- What becomes of the PFDs in a UP function that received a PFD Management Request. `partialAcceptance`: both functions announced the PAPFD feature. `done`: all that the request asks for could be done. `partPossible`: it could be done for a part. `before`, `after`: the PFDs that the UP function has.
`cause`, `offending`: what its response says.
From: 29.244 6.2.5.3, 29.244 7.4.3.1 -/
structure PfdUpdate where
  partialAcceptance : Bool := false
  partPossible : Bool := false
  before : List PfdSet := []
  request : List PfdSet := []
  done : Bool
  after : Option (List PfdSet) := none
  cause : Option Nat := none
  offending : Option Nat := none
deriving DecidableEq
def pfdUpdateOf (s : PfcpNet) (q : Travelling) : List PfdUpdate :=
  let n := s.node q.target
  if !q.message.is .pfdManagementRequest then [] else
  let both := (s.cpAnnounces q.source q.target .partialPfdAcceptance).getD false && (s.upAnnounces q.source q.target .partialPfdAcceptance).getD false
  n.handled.toList.map fun d => { partialAcceptance := both, partPossible := n.couldAcceptPart, before := n.pfds, request := q.message.pfdSets, done := d }
def pfdUpdates (s : PfcpStep) : List PfdUpdate := match s.happens with
  | .acts n (.holdsPfds l) => (lastReceivedBy s n).toList.flatMap fun q => (pfdUpdateOf s.before q).map ({ · with after := some l })
  | .passes m (some q) => (pfdUpdateOf s.before q).map ({ · with cause := m.message.cause, offending := (m.message.element 40).map number })
  | _ => []

/-- The UP function deletes the PFDs that it had for the Application IDs of the request, and stores those that the request gives for them. A request without any Application ID's PFDs deletes all. The PFDs of the other Application IDs stay. -/
abbrev pfdsAreReplaced : Rule PfdUpdate where
  sources := [⟨"29.244", "6.2.5.1"⟩, ⟨"29.244", "6.2.5.3"⟩, ⟨"29.244", "7.4.3.1"⟩, ⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.done = true ∧ x.after.isSome = true
  demands x :=
    ∃ l ∈ x.after, ∀ a ∈ applicationsIn x.before ++ applicationsIn x.request ++ applicationsIn l, pfdsOf l a = if x.request = [] then [] else if a ∈ applicationsIn x.request then pfdsOf x.request a else pfdsOf x.before a
  respected := { before := [⟨[1], [[7]]⟩, ⟨[2], [[8]]⟩], request := [⟨[1], [[9]]⟩], done := true, after := some [⟨[1], [[9]]⟩, ⟨[2], [[8]]⟩] }
  broken := { before := [⟨[1], [[7]]⟩, ⟨[2], [[8]]⟩], request := [⟨[1], [[9]]⟩], done := true, after := some [⟨[1], [[7], [9]]⟩, ⟨[2], [[8]]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdsAreReplaced.watch : Watch pfdsAreReplaced where read := observe pfdUpdates

/-- When some PFDs could not be stored or applied, and one of the two functions does not support the PAPFD feature, the response has an error cause and an Offending IE for the Application ID's PFDs, 58. -/
abbrev failedPfdsAreRefused : Rule PfdUpdate where
  sources := [⟨"29.244", "6.2.5.3"⟩, ⟨"29.244", "5.42"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.done = false ∧ x.partialAcceptance = false ∧ x.cause.isSome = true
  demands x := (∃ c ∈ x.cause, rejecting c = true) ∧ x.offending = some 58
  respected := { request := [⟨[1], [[9]]⟩], done := false, cause := some 69, offending := some 58 }
  broken := { request := [⟨[1], [[9]]⟩], done := false, cause := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedPfdsAreRefused.watch : Watch failedPfdsAreRefused where read := observe pfdUpdates

/-- The UP function then discards all that it received, as if there had been no request. -/
abbrev refusedPfdsAreDiscarded : Rule PfdUpdate where
  sources := [⟨"29.244", "6.2.5.3"⟩, ⟨"29.244", "5.42"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.done = false ∧ x.partialAcceptance = false ∧ x.after.isSome = true
  demands x := ∃ l ∈ x.after, ∀ a ∈ applicationsIn x.before ++ applicationsIn x.request ++ applicationsIn l, pfdsOf l a = pfdsOf x.before a
  respected := { before := [⟨[1], [[7]]⟩], request := [⟨[1], [[9]]⟩, ⟨[2], [[0]]⟩], done := false, after := some [⟨[1], [[7]]⟩] }
  broken := { before := [⟨[1], [[7]]⟩], request := [⟨[1], [[9]]⟩, ⟨[2], [[0]]⟩], done := false, after := some [⟨[1], [[9]]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedPfdsAreDiscarded.watch : Watch refusedPfdsAreDiscarded where read := observe pfdUpdates

/-- When both functions support the PAPFD feature, the UP function should accept the request partially, if possible, with the cause "Request partially accepted", 3. -/
abbrev pfdsShouldBeAcceptedInPart : Rule PfdUpdate where
  sources := [⟨"29.244", "6.2.5.3"⟩, ⟨"29.244", "5.42"⟩]
  strength := .should
  actors := ["UP function"]
  applies x := x.done = false ∧ x.partialAcceptance = true ∧ x.partPossible = true ∧ x.cause.isSome = true
  demands x := x.cause = some 3
  respected := { partialAcceptance := true, partPossible := true, request := [⟨[1], [[9]]⟩, ⟨[2], [[0]]⟩], done := false, cause := some 3 }
  broken := { partialAcceptance := true, partPossible := true, request := [⟨[1], [[9]]⟩, ⟨[2], [[0]]⟩], done := false, cause := some 69 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdsShouldBeAcceptedInPart.watch : Watch pfdsShouldBeAcceptedInPart where read := observe pfdUpdates

/-- PFDs of an Application ID, and a session of the UP function that provisioned them.
From: 29.244 6.2.5.1 -/
structure PfdScope where
  provisionedBy : String
  sessionControlledBy : String
  applied : Bool
deriving DecidableEq
def pfdScopes (s : PfcpStep) : List PfdScope := match s.happens with
  | .acts _ (.appliesPfds a b c) => [⟨a, b, c⟩]
  | _ => []

/-- The PFDs provisioned apply to all the PFCP sessions of the UP function, whichever CP function controls them. -/
abbrev pfdsApplyToAllSessions : Rule PfdScope where
  sources := [⟨"29.244", "6.2.5.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.applied = true
  respected := ⟨"smf", "smf2", true⟩
  broken := ⟨"smf", "smf2", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdsApplyToAllSessions.watch : Watch pfdsApplyToAllSessions where read := observe pfdScopes

/-- A PFD that detected the traffic of an application of a session was removed or modified. `startReported`: the UP function had reported the start of the application. `stops`: because of that, the application or its instance stops, or can no longer be detected.
From: 29.244 6.2.5.3 -/
structure DetectionLost where
  startReported : Bool
  stops : Bool
  stopReported : Bool
deriving DecidableEq
def detectionsLost (s : PfcpStep) : List DetectionLost := match s.happens with
  | .acts n (.reportsStop b) => (s.before.node n).lostPfd.toList.map fun (a, c) => ⟨a, c, b⟩
  | _ => []

/-- The UP function reports the stop of the application, or of its instance, to the CP function if it had reported the start. -/
abbrev lostApplicationIsReported : Rule DetectionLost where
  sources := [⟨"29.244", "6.2.5.3"⟩, ⟨"23.501", "5.8.2.8.4"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.startReported = true ∧ x.stops = true
  demands x := x.stopReported = true
  respected := ⟨true, true, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostApplicationIsReported.watch : Watch lostApplicationIsReported where read := observe detectionsLost

end FiveG.Pfcp
