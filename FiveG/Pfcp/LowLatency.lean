import FiveG.Pfcp.ServiceReading

/-! Ultra reliable low latency communication: redundant transmission, and the monitoring of delays (5.24). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Redundant transmission -/

/-- For QoS flows with redundant transmission, the SMF asks the anchor for a second local F-TEID, with the Redundant Transmission Detection Parameters in the PDI or in the Traffic Endpoint of the uplink PDR, and sets FORW and EDRT in the FAR, so that the UPF forwards one copy of each packet and drops the duplicates. -/
abbrev uplinkGetsTwoTunnels : Rule (AimSeen [.redundantUplink]) where
  sources := [⟨"29.244", "5.24.2.1"⟩, ⟨"29.244", "5.24.2.2"⟩, ⟨"29.244", "5.24.2.4"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => (detection x.after p).has 21 && (((detection x.after p).inside 255).contents 21).any choosesFteid && (farsOf x.after p).any fun f => acts f 1 2 && acts f 2 1) = true
  respected := { aim := .redundantUplink, ids := [1], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ group 255 [ie 21 [5], ie 22 [98]]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 1]), (4, ie 42 [1])]⟩] }
  broken := { aim := .redundantUplink, ids := [1], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 1]), (4, ie 42 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkGetsTwoTunnels.watch : Watch uplinkGetsTwoTunnels where read := observe (aimsSeen [.redundantUplink])

/-- The SMF may give the two local F-TEIDs different Network Instances, so that the transport paths are disjoint. -/
abbrev tunnelsMayUseTwoNetworkInstances : Rule (AimSeen [.redundantUplink]) where
  sources := [⟨"29.244", "5.24.2.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => ((detection x.after p).inside 255).has 22 && ((detection x.after p).inside 255).first 22 != (detection x.after p).first 22) = true
  respected := { aim := .redundantUplink, ids := [1], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ group 255 [ie 21 [5], ie 22 [98]]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 1]), (4, ie 42 [1])]⟩] }
  broken := { aim := .redundantUplink, ids := [1], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ group 255 [ie 21 [5]]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 1]), (4, ie 42 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelsMayUseTwoNetworkInstances.watch : Watch tunnelsMayUseTwoNetworkInstances where read := observe (aimsSeen [.redundantUplink])

/-- For the downlink, the SMF provisions a FAR with FORW and DFRT, a first remote F-TEID in the Forwarding Parameters, and in the Redundant Transmission Forwarding Parameters the F-TEID of the second tunnel, with its Network Instance if it differs from that of the first. -/
abbrev downlinkIsDuplicated : Rule (AimSeen [.redundantDownlink]) where
  sources := [⟨"29.244", "5.24.2.1"⟩, ⟨"29.244", "5.24.2.2"⟩, ⟨"29.244", "5.24.2.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => (farsOf x.after p).any fun f => acts f 1 2 && acts f 1 8 && (forwardingOf f).has 84 && (f.elements.inside 270).has 84 && (forwardingOf f).first 84 != (f.elements.inside 270).first 84 && (x.value.isEmpty || (f.elements.inside 270).first 22 == some x.value)) = true
  respected := { aim := .redundantDownlink, ids := [1], value := [98], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [130, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]), (270, ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2] ++ ie 22 [98])]⟩] }
  broken := { aim := .redundantDownlink, ids := [1], value := [98], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [130, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def downlinkIsDuplicated.watch : Watch downlinkIsDuplicated where read := observe (aimsSeen [.redundantDownlink])

/-- The SMF may first ask for one local F-TEID, or give one remote F-TEID, and for the second one later, when it updates the PDR or the FAR, if the redundant tunnels are not established with the PDU session. -/
abbrev secondTunnelMayComeLater : Rule (AimSeen [.redundantUplink, .redundantDownlink]) where
  sources := [⟨"29.244", "5.24.2.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.message = .sessionModificationRequest
  respected := { aim := .redundantUplink, ids := [1], message := .sessionModificationRequest, request := [(9, ie 56 [0, 1] ++ group 2 [ie 20 [0], ie 21 [5], group 255 [ie 21 [5]]]), (10, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 1])], before := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1])]⟩], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ group 255 [ie 21 [5]]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 1]), (4, ie 42 [1])]⟩] }
  broken := { aim := .redundantUplink, ids := [1], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ group 255 [ie 21 [5]]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 1]), (4, ie 42 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondTunnelMayComeLater.watch : Watch secondTunnelMayComeLater where read := observe (aimsSeen [.redundantUplink, .redundantDownlink])

/-- The request takes the second local F-TEID of this PDR away, in its PDI or in its Traffic Endpoint. -/
def detectionRemoved {l : List ServiceAim} (x : AimSeen l) (pdr : Nat) : Bool :=
  let ends := (((x.numbered pdr).map fun p => (p.elements.inside 2).contents 131)).getD []
  ((x.request.contents 9).map elementsOf).any (fun e => (e.first 56).map number == some pdr && (e.inside 2).contains (255, []))
    || ((x.request.contents 129).map elementsOf).any fun e => (e.first 131).any ends.contains && e.contains (255, [])
/-- The request takes the second remote F-TEID of the FAR of this PDR away. -/
def forwardingRemoved {l : List ServiceAim} (x : AimSeen l) (pdr : Nat) : Bool :=
  (x.numbered pdr).any fun p => (p.elements.contents 108).any fun i => ((x.request.contents 10).map elementsOf).any fun e => e.first 108 == some i && e.contains (270, [])
/-- When redundant transmission is no longer needed, the SMF removes one of the tunnels: it updates the PDI or the Traffic Endpoint of the uplink PDR with Redundant Transmission Detection Parameters of null length, and the FAR of the downlink PDR with Redundant Transmission Forwarding Parameters of null length, and sets DFRT and EDRT to 0 in these FARs. -/
abbrev secondTunnelIsRemoved : Rule (AimSeen [.redundancyEnds]) where
  sources := [⟨"29.244", "5.24.2.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.message = .sessionModificationRequest ∧ x.eachPdr (fun p => (farsOf x.after p).all fun f => !acts f 1 8 && !acts f 2 1) = true ∧ (x.ids.take (number x.value)).all (detectionRemoved x) = true ∧ (x.ids.drop (number x.value)).all (forwardingRemoved x) = true
  respected := { aim := .redundancyEnds, ids := [1, 2], value := [1], message := .sessionModificationRequest, request := [(9, ie 56 [0, 1] ++ group 2 [ie 20 [0], ie 21 [5], ie 255 []]), (10, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 0]), (10, ie 108 [0, 0, 0, 2] ++ ie 44 [2, 0] ++ ie 270 [])], before := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ group 255 [ie 21 [5]]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1]), (108, [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 1]), (4, ie 42 [1])]⟩, ⟨3, 2, [(44, [130, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]), (270, ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1]), (108, [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  broken := { aim := .redundancyEnds, ids := [1, 2], value := [1], message := .sessionModificationRequest, request := [(9, ie 56 [0, 1] ++ group 2 [ie 20 [0], ie 21 [5], ie 255 []]), (10, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 0])], before := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ group 255 [ie 21 [5]]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1]), (108, [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 1]), (4, ie 42 [1])]⟩, ⟨3, 2, [(44, [130, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]), (270, ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1]), (108, [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondTunnelIsRemoved.watch : Watch secondTunnelIsRemoved where read := observe (aimsSeen [.redundancyEnds])

/-- Each deed with the circumstances that call for it. -/
def redundancyStopsCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.freesTheSecondTunnel, [[.redundancyRemoved]]), (.stopsRedundancy, [[.redundancyRemoved]])]
/-- When so instructed, the anchor removes the local and the remote F-TEID for redundant transmission, stops to duplicate packets, and stops to detect and eliminate duplicates. -/
abbrev redundancyStops : Rule (Service [.freesTheSecondTunnel, .stopsRedundancy]) where
  sources := [⟨"29.244", "5.24.2.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor redundancyStopsCases = true
  demands x := x.done = true
  respected := ⟨.freesTheSecondTunnel, [.redundancyRemoved], true⟩
  broken := ⟨.freesTheSecondTunnel, [.redundancyRemoved], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundancyStops.watch : Watch redundancyStops where read := observe (services [.freesTheSecondTunnel, .stopsRedundancy])

def redundantCopies (s : PfcpStep) : List RedundantCopy := match s.happens with | .acts _ (.makesARedundantCopy x) => [x] | _ => []
/-- The anchor builds the duplicate of a downlink packet with the Redundant Transmission Forwarding Parameters and, for what they do not have, with the Forwarding Parameters; it puts the same sequence number in the PDU Session Container of the packet and of its duplicate. -/
abbrev copyFollowsTheParameters : Rule (RedundantCopy) where
  sources := [⟨"29.244", "5.24.2.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.copySequence = x.sequence ∧ ∀ t ∈ typesIn (x.forwarding ++ x.redundant), Elements.contents x.used t = if Elements.has x.redundant t = true then Elements.contents x.redundant t else Elements.contents x.forwarding t
  respected := ⟨7, 7, [(84, [1]), (22, [97]), (30, [9])], [(84, [2])], [(84, [2]), (22, [97]), (30, [9])]⟩
  broken := ⟨7, 8, [(84, [1])], [(84, [2])], [(84, [2])]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def copyFollowsTheParameters.watch : Watch copyFollowsTheParameters where read := observe redundantCopies

/-- When the UE asks for a PDU session, the CP function may select for it a UPF that supports redundant transmission at the transport layer. -/
abbrev upfMayBeSelectedForRedundantTransport : Rule (Service [.selectsForRedundantTransport]) where
  sources := [⟨"29.244", "5.24.3"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor [(.selectsForRedundantTransport, [[.redundantTransportAnnounced, .sessionBeingEstablished]])] = true
  demands x := x.done = true
  respected := ⟨.selectsForRedundantTransport, [.redundantTransportAnnounced, .sessionBeingEstablished], true⟩
  broken := ⟨.selectsForRedundantTransport, [.redundantTransportAnnounced, .sessionBeingEstablished], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfMayBeSelectedForRedundantTransport.watch : Watch upfMayBeSelectedForRedundantTransport where read := observe (services [.selectsForRedundantTransport])


/-! ## Monitoring the delay of QoS flows -/

/-- The QoS Monitoring per QoS flow Control Information of the SRRs for this QFI. -/
def monitoringOf (rules : List SessionRule) (qfi : UInt8) : List Elements := (rules.filter (·.kind == 212)).flatMap fun r => ((r.elements.contents 242).map elementsOf).filter fun c => (c.contents 124).contains [qfi]
/-- The packet delays that it asks for: 1 downlink, 2 uplink, 4 round trip. -/
def delaysAsked (c : Elements) : Nat := lowBits ((c.first 243).getD []) % 8
/-- It has a threshold for one of the delays at least. -/
def thresholdsFit (c : Elements) : Bool := [1, 2, 3].any (c.bit 245)
/-- To have the packet delay of QoS flows monitored, the SMF gives a QoS Monitoring per QoS flow Control Information that asks for the downlink, the uplink or the round-trip delay; it has the Packet Delay Thresholds for these delays when event triggered reporting is required, and the Measurement Period when periodic or event triggered reporting is. -/
abbrev delayMonitoringIsControlled : Rule (AimSeen [.delayMonitored]) where
  sources := [⟨"29.244", "5.24.4.1"⟩, ⟨"29.244", "5.24.4.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := ∀ q ∈ x.value.drop 2, (monitoringOf x.after q).any (fun c => delaysAsked c == lowBits x.value && c.bit 244 1 == bitOf x.value 2 1 && c.bit 244 2 == bitOf x.value 2 2 && (!bitOf x.value 2 1 || thresholdsFit c) && (lowBits (x.value.drop 1) == 0 || c.has 64)) = true
  respected := { aim := .delayMonitored, value := [1, 3, 5], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 2], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 124 [5]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1])]⟩, ⟨212, 1, [(242, ie 124 [5] ++ ie 243 [1] ++ ie 244 [3] ++ ie 245 [1, 0, 0, 0, 9] ++ ie 64 [0, 0, 0, 9])]⟩] }
  broken := { aim := .delayMonitored, value := [1, 3, 5], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 2], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 124 [5]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1])]⟩, ⟨212, 1, [(242, ie 124 [5] ++ ie 243 [1] ++ ie 244 [3] ++ ie 245 [1, 0, 0, 0, 9])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayMonitoringIsControlled.watch : Watch delayMonitoringIsControlled where read := observe (aimsSeen [.delayMonitored])

/-- The SMF may ask a UPF that announced QFQM to monitor the packet delay per QoS flow per UE, when it establishes or modifies a PFCP session. -/
abbrev delayMonitoringMayBeAsked : Rule (Service [.asksForDelayMonitoring]) where
  sources := [⟨"29.244", "5.24.4.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor [(.asksForDelayMonitoring, [[.flowMonitoringAnnounced]])] = true
  demands x := x.done = true
  respected := ⟨.asksForDelayMonitoring, [.flowMonitoringAnnounced], true⟩
  broken := ⟨.asksForDelayMonitoring, [.flowMonitoringAnnounced], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayMonitoringMayBeAsked.watch : Watch delayMonitoringMayBeAsked where read := observe (services [.asksForDelayMonitoring])

/-- The request creates or updates an SRR for a downlink, uplink or round-trip packet delay. -/
def asksForADelay (l : Elements) : Bool := (rulesBy (·.create) l ++ rulesBy (·.update) l).any fun r => r.kind == 212 && ((r.elements.contents 242).map elementsOf).any fun c => delaysAsked c != 0
/-- The SMF asks for the monitoring of the packet delay of a QoS flow only if the UPF announced QFQM. -/
abbrev delayMonitoringNeedsTheFeature : Rule (Asked 242) where
  sources := [⟨"29.244", "5.24.4.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.allows .qosFlowMonitoring = true
  respected := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 2], asked := [(212, ie 215 [1] ++ group 242 [ie 124 [5], ie 243 [1], ie 244 [2], ie 64 [0, 0, 0, 9]])] }
  broken := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 1], asked := [(212, ie 215 [1] ++ group 242 [ie 124 [5], ie 243 [1], ie 244 [2], ie 64 [0, 0, 0, 9]])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayMonitoringNeedsTheFeature.watch : Watch delayMonitoringNeedsTheFeature where read := observe (asked 242 asksForADelay)

def monitoringPackets (s : PfcpStep) : List MonitoringPacket := match s.happens with | .acts _ (.sendsAMonitoringPacket x) => [x] | _ => []
/-- To monitor the delay of a QoS flow, the UPF takes downlink payload packets of the flow when there are some, and otherwise creates dummy GTP-U packets. In their PDU Session Container it sets the flag QMP, puts the QFI of the flow and inserts a time stamp; but no time stamp when the monitoring is based on GTP-U path monitoring. -/
abbrev monitoringPacketsAreMarked : Rule (MonitoringPacket) where
  sources := [⟨"29.244", "5.24.4.3"⟩, ⟨"29.244", "5.24.5.4"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.payloadUsed = x.payloadAvailable ∧ x.marked = true ∧ x.qfi ∈ x.monitored ∧ x.timeStamp = !x.byPath
  respected := ⟨true, true, true, true, 5, [5], false⟩
  broken := ⟨true, true, true, true, 5, [5], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringPacketsAreMarked.watch : Watch monitoringPacketsAreMarked where read := observe monitoringPackets

/-- Each deed with the circumstances that call for it. -/
def delayIsReportedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.measuresTheDelay, [[.monitoredUplinkPacket]]), (.reportsTheDelay, [[.delayBeyondItsThreshold, .eventReportingAsked], [.measurementPeriodOver, .periodicReportingAsked], [.monitoringStopped]]), (.reportsTheMissingDelay, [[.noTimeStampForAPeriod, .eventReportingAsked], [.noTimeStampForAPeriod, .periodicReportingAsked]]), (.comparesWithTheNewLimits, [[.newMonitoringLimits]])]
/-- The UPF measures the packet delay from the uplink packets of the monitored QoS flows. It reports it when the delay exceeds its threshold, with event triggered reporting; at each Measurement Period, with periodic reporting; and when the SMF stops the monitoring. When no time stamp came for longer than the Measurement Period, with either kind of reporting, it reports a failure. New limits count at once for the measurement under way. -/
abbrev delayIsReported : Rule (Service [.measuresTheDelay, .reportsTheDelay, .reportsTheMissingDelay, .comparesWithTheNewLimits]) where
  sources := [⟨"29.244", "5.24.4.1"⟩, ⟨"29.244", "5.24.4.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor delayIsReportedCases = true
  demands x := x.done = true
  respected := ⟨.measuresTheDelay, [.monitoredUplinkPacket], true⟩
  broken := ⟨.measuresTheDelay, [.monitoredUplinkPacket], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayIsReported.watch : Watch delayIsReported where read := observe (services [.measuresTheDelay, .reportsTheDelay, .reportsTheMissingDelay, .comparesWithTheNewLimits])

/-- Each deed with the circumstances that call for it. -/
def nextDelayReportMayFollowCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.reportsADelayAgain, [[.waitingTimeOver]])]
/-- After an event triggered report, the UPF may send the next one once the minimum waiting time given by the SMF is over. -/
abbrev nextDelayReportMayFollow : Rule (Service [.reportsADelayAgain]) where
  sources := [⟨"29.244", "5.24.4.3"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := x.calledFor nextDelayReportMayFollowCases = true
  demands x := x.done = true
  respected := ⟨.reportsADelayAgain, [.waitingTimeOver], true⟩
  broken := ⟨.reportsADelayAgain, [.waitingTimeOver], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nextDelayReportMayFollow.watch : Watch nextDelayReportMayFollow where read := observe (services [.reportsADelayAgain])

/-- The UPF sends the next event triggered report only after the minimum waiting time given by the SMF. -/
abbrev nextDelayReportWaits : Rule (Service [.reportsADelayAgain]) where
  sources := [⟨"29.244", "5.24.4.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.done = true
  demands x := x.calledFor nextDelayReportMayFollowCases = true
  respected := ⟨.reportsADelayAgain, [.waitingTimeOver], true⟩
  broken := ⟨.reportsADelayAgain, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nextDelayReportWaits.watch : Watch nextDelayReportWaits where read := observe (services [.reportsADelayAgain])

/-- The QoS Monitoring Reports in the Session Reports of a message. -/
def flowDelayReports (l : Elements) : List Elements := (l.contents 214).flatMap fun o => ((elementsOf o).contents 247).map elementsOf
/-- The UPF reports to the SMF in a PFCP Session Report Request, with a QoS Monitoring Report for each QoS flow that has the delays measured, or the indication of a failure, in the QoS Monitoring Measurement. -/
abbrev delayReportHasItsValues : Rule (AimSeen [.delayReported]) where
  sources := [⟨"29.244", "5.24.4.1"⟩, ⟨"29.244", "5.24.4.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.message = .sessionReportRequest ∧ x.request.bit 39 6 = true ∧ ∀ q ∈ x.value.drop 1, (flowDelayReports x.request).any (fun r => (r.contents 124).contains [q] && [1, 2, 3, 4].all fun b => !bitOf x.value 1 b || r.bit 248 b) = true
  respected := { aim := .delayReported, value := [1, 5, 6], message := .sessionReportRequest, request := [(39, [32]), (214, ie 215 [1] ++ group 247 [ie 124 [5], ie 248 [1, 0, 0, 0, 9], ie 156 [0, 0, 0, 1]] ++ group 247 [ie 124 [6], ie 248 [1, 0, 0, 0, 9], ie 156 [0, 0, 0, 1]])], after := [] }
  broken := { aim := .delayReported, value := [1, 5, 6], message := .sessionReportRequest, request := [(39, [32]), (214, ie 215 [1] ++ group 247 [ie 124 [5], ie 248 [1, 0, 0, 0, 9], ie 156 [0, 0, 0, 1]])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayReportHasItsValues.watch : Watch delayReportHasItsValues where read := observe (aimsSeen [.delayReported])

/-- One request may have several QoS Monitoring Reports, for the packet delays of several QoS flows. -/
abbrev delayReportsMayComeTogether : Rule (AimSeen [.delayReported]) where
  sources := [⟨"29.244", "5.24.4.3"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := 2 ≤ (flowDelayReports x.request).length
  respected := { aim := .delayReported, value := [1, 5, 6], message := .sessionReportRequest, request := [(39, [32]), (214, ie 215 [1] ++ group 247 [ie 124 [5], ie 248 [1, 0, 0, 0, 9], ie 156 [0, 0, 0, 1]] ++ group 247 [ie 124 [6], ie 248 [1, 0, 0, 0, 9], ie 156 [0, 0, 0, 1]])], after := [] }
  broken := { aim := .delayReported, value := [1, 5, 6], message := .sessionReportRequest, request := [(39, [32]), (214, ie 215 [1] ++ group 247 [ie 124 [5], ie 248 [1, 0, 0, 0, 9], ie 156 [0, 0, 0, 1]])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayReportsMayComeTogether.watch : Watch delayReportsMayComeTogether where read := observe (aimsSeen [.delayReported])


/-! ## Monitoring the delay of GTP-U paths -/

/-- The SMF may ask a UPF that is known to support GPQM to measure the packet delay of GTP-U paths, when it sets up or updates the PFCP association. -/
abbrev pathMonitoringMayBeAsked : Rule (Service [.asksForPathMonitoring]) where
  sources := [⟨"29.244", "5.24.5.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor [(.asksForPathMonitoring, [[.pathMonitoringKnown]])] = true
  demands x := x.done = true
  respected := ⟨.asksForPathMonitoring, [.pathMonitoringKnown], true⟩
  broken := ⟨.asksForPathMonitoring, [.pathMonitoringKnown], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathMonitoringMayBeAsked.watch : Watch pathMonitoringMayBeAsked where read := observe (services [.asksForPathMonitoring])

/-- To have the packet delay of GTP-U paths measured, the SMF gives a GTP-U Path QoS Control Information in a PFCP Association Setup or Update Request, to a UPF known to support GPQM: it has the remote GTP-U peers or the interface types of the paths, the Network Instance for each of these peers if it is available, the DSCPs if there are some, and at least one kind of report, with the period for a periodic one, and a threshold for the average, minimum or maximum delay for one triggered by events. -/
abbrev pathMonitoringIsDescribed : Rule (AimSeen [.pathsMonitored]) where
  sources := [⟨"29.244", "5.24.5.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.message ∈ [.associationSetupRequest, .associationUpdateRequest] ∧ (x.up ≠ [] → x.supports .pathMonitoring = true) ∧ ((x.request.contents 238).map elementsOf).any (fun c => (c.has 103 || c.has 241) && (x.ids.isEmpty || (c.contents 103).all fun p => bitOf p 1 4) && lowBits ((c.first 237).getD []) == lowBits x.value && lowBits x.value % 8 != 0 && (!bitOf x.value 1 1 || c.has 64) && (!bitOf x.value 1 2 || [234, 235, 236].any c.has) && (x.value.drop 1).all fun d => (c.contents 30).any fun o => o.head? == some d) = true
  respected := { aim := .pathsMonitored, ids := [1], value := [3, 184], message := .associationUpdateRequest, up := [0, 0, 0, 0, 4], request := [(238, ie 103 [10, 10, 0, 0, 9, 0, 1, 97] ++ ie 237 [3] ++ ie 30 [184, 252] ++ ie 64 [0, 0, 0, 9] ++ ie 234 [0, 0, 0, 5])], after := [] }
  broken := { aim := .pathsMonitored, ids := [1], value := [3, 184], message := .associationUpdateRequest, up := [0, 0, 0, 0, 4], request := [(238, ie 103 [2, 10, 0, 0, 9] ++ ie 237 [3])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathMonitoringIsDescribed.watch : Watch pathMonitoringIsDescribed where read := observe (aimsSeen [.pathsMonitored])

/-- Each deed with the circumstances that call for it. -/
def pathsAreMeasuredCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.sendsEchoRequests, [[.pathMonitoringAsked]]), (.monitorsEveryMatchingPath, [[.pathsNamedByInterface]]), (.reportsThePathDelay, [[.immediateReportAsked], [.pathPeriodOver], [.pathThresholdExceeded, .firstPathReport], [.pathThresholdExceeded, .pathWaitingTimeOver]])]
/-- The UPF measures the round-trip time of the GTP-U paths with Echo Requests, with each DSCP asked for; for paths named by their interface types, those of all PFCP sessions that have a FAR with a matching Destination Interface Type. It reports at once, periodically, and the first time that a threshold is exceeded, as the SMF asked. -/
abbrev pathsAreMeasured : Rule (Service [.sendsEchoRequests, .monitorsEveryMatchingPath, .reportsThePathDelay]) where
  sources := [⟨"29.244", "5.24.5.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor pathsAreMeasuredCases = true
  demands x := x.done = true
  respected := ⟨.sendsEchoRequests, [.pathMonitoringAsked], true⟩
  broken := ⟨.sendsEchoRequests, [.pathMonitoringAsked], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathsAreMeasured.watch : Watch pathsAreMeasured where read := observe (services [.sendsEchoRequests, .monitorsEveryMatchingPath, .reportsThePathDelay])

/-- After the first event triggered report, the UPF sends the next one for the same kind of measurement and the same remote GTP-U peer only if a threshold is exceeded once the minimum waiting time is over. -/
abbrev nextPathReportWaits : Rule (Service [.reportsAThresholdAgain]) where
  sources := [⟨"29.244", "5.24.5.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.done = true
  demands x := x.calledFor [(.reportsAThresholdAgain, [[.pathThresholdExceeded, .pathWaitingTimeOver]])] = true
  respected := ⟨.reportsAThresholdAgain, [.pathThresholdExceeded, .pathWaitingTimeOver], true⟩
  broken := ⟨.reportsAThresholdAgain, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nextPathReportWaits.watch : Watch nextPathReportWaits where read := observe (services [.reportsAThresholdAgain])

def pathDelays (s : PfcpStep) : List PathDelay := match s.happens with | .acts _ (.computesAPathDelay x) => [x] | _ => []
/-- The packet delay of a GTP-U path is half the measured round-trip time plus the internal processing time of the UPF. -/
abbrev pathDelayIsHalfTheRoundTrip : Rule (PathDelay) where
  sources := [⟨"29.244", "5.24.5.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := 2 * x.delay = x.roundTrip + 2 * x.processing
  respected := ⟨100, 7, 57⟩
  broken := ⟨100, 7, 107⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathDelayIsHalfTheRoundTrip.watch : Watch pathDelayIsHalfTheRoundTrip where read := observe pathDelays

/-- The UPF reports the packet delay of GTP-U paths with GTP-U Path QoS Reports in a PFCP Node Report Request. -/
abbrev pathReportIsANodeReport : Rule (AimSeen [.pathDelayReported]) where
  sources := [⟨"29.244", "5.24.5.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.message = .nodeReportRequest ∧ x.request.bit 101 4 = true ∧ ((x.request.contents 239).any fun o => ((elementsOf o).contents 103).contains x.value) = true
  respected := { aim := .pathDelayReported, value := [2, 10, 0, 0, 9], message := .nodeReportRequest, request := [(60, [0, 10, 0, 0, 2]), (101, [8]), (239, ie 103 [2, 10, 0, 0, 9] ++ ie 237 [2] ++ ie 156 [0, 0, 0, 1] ++ group 240 [ie 234 [0, 0, 0, 6]])], after := [] }
  broken := { aim := .pathDelayReported, value := [2, 10, 0, 0, 9], message := .nodeReportRequest, request := [(101, [1])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathReportIsANodeReport.watch : Watch pathReportIsANodeReport where read := observe (aimsSeen [.pathDelayReported])

/-- When the delay of a QoS flow is monitored on the basis of GTP-U paths, the SMF sets GTPUPM in the Requested QoS Monitoring for the anchor, and gives the anchor and each intermediate UPF the Transport Delay Reporting in the uplink PDRs of the flow, for the path from the preceding uplink GTP-U entity. -/
abbrev pathBasedMonitoringIsAsked : Rule (AimSeen [.delayMonitoredByPaths]) where
  sources := [⟨"29.244", "5.24.5.3"⟩]
  strength := .must
  actors := ["SMF", "CP function", "I-SMF"]
  applies _ := True
  demands x := x.eachPdr (fun p => (p.elements.inside 271).has 103) = true ∧ (x.value.head? = some 1 → ∀ q ∈ x.value.drop 1, (monitoringOf x.after q).any (fun c => c.bit 243 4 && delaysAsked c != 0) = true)
  respected := { aim := .delayMonitoredByPaths, ids := [1], value := [1, 5], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 6], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 124 [5]), (95, [0]), (108, [0, 0, 0, 1]), (271, ie 103 [2, 10, 0, 0, 9])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1])]⟩, ⟨212, 1, [(242, ie 124 [5] ++ ie 243 [9] ++ ie 244 [2] ++ ie 64 [0, 0, 0, 9])]⟩] }
  broken := { aim := .delayMonitoredByPaths, ids := [1], value := [1, 5], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 6], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 124 [5]), (95, [0]), (108, [0, 0, 0, 1]), (271, ie 103 [2, 10, 0, 0, 9])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1])]⟩, ⟨212, 1, [(242, ie 124 [5] ++ ie 243 [1] ++ ie 244 [2] ++ ie 64 [0, 0, 0, 9])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathBasedMonitoringIsAsked.watch : Watch pathBasedMonitoringIsAsked where read := observe (aimsSeen [.delayMonitoredByPaths])

/-- The SMF may have the uplink, downlink or round-trip delay of one or more QoS flows of a PDU session monitored on the basis of GTP-U path monitoring. -/
abbrev delayMayBeMonitoredByPaths : Rule (Service [.monitorsByPaths]) where
  sources := [⟨"29.244", "5.24.5.3"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor [(.monitorsByPaths, [[.delayWanted]])] = true
  demands x := x.done = true
  respected := ⟨.monitorsByPaths, [.delayWanted], true⟩
  broken := ⟨.monitorsByPaths, [.delayWanted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayMayBeMonitoredByPaths.watch : Watch delayMayBeMonitoredByPaths where read := observe (services [.monitorsByPaths])

def transportDelays (s : PfcpStep) : List TransportDelay := match s.happens with | .acts _ (.addsAPathDelay x) => [x] | _ => []
/-- When so asked, each UPF adds, for the uplink packets that carry the uplink or downlink delay of the RAN, the delay of the GTP-U path from the preceding uplink GTP-U entity to the N3/N9 delay that it received. An intermediate UPF writes the sum in the packet that it forwards; the anchor adds the delay of the RAN to it, which gives the uplink or downlink delay. -/
abbrev transportDelaysAddUp : Rule (TransportDelay) where
  sources := [⟨"29.244", "5.24.5.3"⟩, ⟨"29.244", "5.24.5.4"⟩]
  strength := .must
  actors := ["UPF", "UP function", "I-UPF"]
  applies _ := True
  demands x := x.sum = x.received + x.path ∧ (x.intermediate = false → x.measured = x.ran.map (· + x.sum))
  respected := ⟨12, 5, 17, true, none, none⟩
  broken := ⟨17, 6, 23, false, some 40, some 40⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportDelaysAddUp.watch : Watch transportDelaysAddUp where read := observe transportDelays

end FiveG.Pfcp
