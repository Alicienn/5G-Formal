import FiveG.Pfcp.FeatureReading

/-! Traffic parameters of QoS flows, and services with a high data rate and a low latency: 29.244 5.37 and 5.38. What needs a feature of the UPF is in `FeatureUse.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 5.37 Traffic parameters -/

/-- To have traffic parameters measured, the SMF provisions an SRR with Traffic Parameter Measurement Control Information, which has the QFIs of the QoS flows, the parameters, and either a Measurement Period for periodic reports or a threshold that triggers them. -/
abbrev trafficParametersAreAskedInAnSrr : Rule (GoalSeen [.trafficMeasured]) where
  sources := [⟨"29.244", "5.37.2"⟩, ⟨"29.244", "5.38.4.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachFlow 323 (fun c => (if x.wishes 1 then c.has 64 && !c.has 325 else c.has 325 && !c.has 64) && c.first 328 == some (x.value.drop 1)) = true
  respected := wished .trafficMeasured [5] [1, 4] [srr 1 [group 323 [ie 124 [5], ie 328 [4], ie 64 [0, 0, 0, 9]]]]
  broken := wished .trafficMeasured [5] [1, 4] [srr 1 [group 323 [ie 124 [5], ie 328 [4]]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficParametersAreAskedInAnSrr.watch : Watch trafficParametersAreAskedInAnSrr where read := observe (goalsSeen [.trafficMeasured])

/-- The SMF may request the UPF to measure traffic parameters of a QoS flow. -/
abbrev trafficParametersMayBeMeasured : Rule (GoalSeen [.trafficMeasured]) where
  sources := [⟨"29.244", "5.37.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachFlow 323 (fun _ => true) = true
  respected := wished .trafficMeasured [5] [1, 4] [srr 1 [group 323 [ie 124 [5], ie 328 [4], ie 64 [0, 0, 0, 9]]]]
  broken := wished .trafficMeasured [5] [1, 4] [srr 1 []]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficParametersMayBeMeasured.watch : Watch trafficParametersMayBeMeasured where read := observe (goalsSeen [.trafficMeasured])

/-- The SMF may stop the measurement of traffic parameters for a QoS flow, by the removal of the SRR, or by an update of it without the control information or without the QFI. -/
abbrev trafficMeasurementMayBeStopped : Rule (GoalSeen [.trafficNoLongerMeasured]) where
  sources := [⟨"29.244", "5.37.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.ids ≠ [] ∧ x.ids.any (fun i => (x.controls 323).any fun c => (c.contents 124).any (number · == i)) = false
  respected := wished .trafficNoLongerMeasured [5] [] [srr 1 [group 323 [ie 124 [5], ie 124 [6], ie 328 [4]]]] (some [group 213 [srrId 1, group 323 [ie 124 [6], ie 328 [4]]]])
  broken := wished .trafficNoLongerMeasured [5] [] [srr 1 [group 323 [ie 124 [5], ie 124 [6], ie 328 [4]]]] (some [])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficMeasurementMayBeStopped.watch : Watch trafficMeasurementMayBeStopped where read := observe (goalsSeen [.trafficNoLongerMeasured])

/-! ## 5.38.4 N6 jitter, periodicities and data bursts -/

/-- To have the N6 jitter measured, the SMF asks for it in the Traffic Parameter Measurement Indication; it also asks for the downlink or the uplink periodicity when the PCF did not give it, and includes the DL Periodicity when it has it. -/
abbrev jitterMeasurementSaysWhatIsKnown : Rule (GoalSeen [.jitterMeasured]) where
  sources := [⟨"29.244", "5.38.4.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachFlow 323 (fun c => c.bit 328 3 && c.bit 328 2 == x.wishes 1 && c.bit 328 1 == x.wishes 2 && c.first 326 == if x.value.length ≤ 1 then none else some (x.value.drop 1)) = true
  respected := wished .jitterMeasured [5] [2, 0, 0, 1, 0] [srr 1 [group 323 [ie 124 [5], ie 328 [5], ie 326 [0, 0, 1, 0], ie 325 [1, 0, 9]]]]
  broken := wished .jitterMeasured [5] [2, 0, 0, 1, 0] [srr 1 [group 323 [ie 124 [5], ie 328 [5], ie 325 [1, 0, 9]]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jitterMeasurementSaysWhatIsKnown.watch : Watch jitterMeasurementSaysWhatIsKnown where read := observe (goalsSeen [.jitterMeasured])

/-! ## 5.38.1, 5.38.3 to 5.38.5 Marking -/

/-- The bit of the QER Indications that asks for a marking. -/
def markingBit (g : RuleGoal) : Nat := match g with | .l4sMarking => 3 | .pduSetMarking => 4 | .burstEndMarking => 2 | .burstSizeMarking => 5 | _ => 6

/-- To have the packets of a QoS flow marked, the SMF sets in the QER of its PDRs the indicator of this marking: for L4S, for PDU Sets, for the end of a data burst, for its size, or for the time to the next one; to stop it, it sets the indicator to 0. All but the marking for L4S are for downlink PDRs. -/
abbrev markingIsAskedInTheQer : Rule (GoalSeen [.l4sMarking, .pduSetMarking, .burstEndMarking, .burstSizeMarking, .nextBurstMarking]) where
  sources := [⟨"29.244", "5.38.1"⟩, ⟨"29.244", "5.38.3"⟩, ⟨"29.244", "5.38.4.4"⟩, ⟨"29.244", "5.38.5.2"⟩, ⟨"29.244", "5.38.5.3"⟩, ⟨"29.244", "5.38.7.2"⟩, ⟨"29.244", "7.5.2.5"⟩, ⟨"29.244", "7.5.4.5"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := (if x.value = [1] then x.eachQer (·.bit 319 (markingBit x.goal)) = true else x.eachPdr (fun p => !(qersOf x.after p).any fun q => q.elements.bit 319 (markingBit x.goal)) = true) ∧ (x.goal ≠ .l4sMarking → x.eachDownlink (fun _ => true) = true)
  respected := wished .l4sMarking [1] [1] [pdr 1 9 [fromSide 0] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [4]]]
  broken := wished .l4sMarking [1] [0] [pdr 1 9 [fromSide 0] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [4]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingIsAskedInTheQer.watch : Watch markingIsAskedInTheQer where read := observe (goalsSeen [.l4sMarking, .pduSetMarking, .burstEndMarking, .burstSizeMarking, .nextBurstMarking])

/-- When the PCC rule has a PDU Set Importance for PDUs that are not marked over N6, the SMF passes it on in the QER. -/
abbrev importanceIsPassedOn : Rule (GoalSeen [.unmarkedImportance]) where
  sources := [⟨"29.244", "5.38.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachQer (fun q => q.first 403 == some x.value) = true
  respected := wished .unmarkedImportance [1] [3] [pdr 1 9 [fromSide 1] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [8], ie 403 [3]]]
  broken := wished .unmarkedImportance [1] [3] [pdr 1 9 [fromSide 1] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [8]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def importanceIsPassedOn.watch : Watch importanceIsPassedOn where read := observe (goalsSeen [.unmarkedImportance])

/-- For the marking of PDU Sets and data bursts and for the expedited transfer, the SMF may give a Protocol Description in the downlink PDRs, to assist the UPF. -/
abbrev protocolMayBeDescribed : Rule (GoalSeen [.assistedDetection]) where
  sources := [⟨"29.244", "5.38.3"⟩, ⟨"29.244", "5.38.4.4"⟩, ⟨"29.244", "5.38.5.2"⟩, ⟨"29.244", "5.38.5.3"⟩, ⟨"29.244", "5.38.5.4"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachDownlink (fun p => (detection x.after p).has 334) = true
  respected := wished .assistedDetection [1] [] [pdr 1 9 [fromSide 1, group 334 [ie 339 [1]]] [farId 1], far 1 2]
  broken := wished .assistedDetection [1] [] [pdr 1 9 [fromSide 1] [farId 1], far 1 2]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protocolMayBeDescribed.watch : Watch protocolMayBeDescribed where read := observe (goalsSeen [.assistedDetection])

/-- What the rule below is about, and when. -/
def l4sStopsWithoutReports.table : List (RuleDeed × List Circumstance) := [(.stopsL4s, [.ranDoesNotReport]), (.stopsL4s, [.targetDoesNotReport])]
/-- The SMF has the ECN marking for L4S stopped when the NG-RAN says that its reports for this marking are not active, and when the target of a handover does not support them. -/
abbrev l4sStopsWithoutReports : Rule (Handling [.stopsL4s]) where
  sources := [⟨"29.244", "5.38.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.due l4sStopsWithoutReports.table = true
  demands x := x.done = true
  respected := ⟨.stopsL4s, [.ranDoesNotReport], true⟩
  broken := ⟨.stopsL4s, [.targetDoesNotReport], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l4sStopsWithoutReports.watch : Watch l4sStopsWithoutReports where read := observe (handlings [.stopsL4s])

/-- What the rule below is about, and when. -/
def markingNeedsTheAccess.table : List (RuleDeed × List Circumstance) := [(.asksForL4s, [.outside3gppAccess]), (.asksForPduSets, [.accessWithoutPduSets])]
/-- The SMF does not ask the UPF for the ECN marking for L4S outside 3GPP access, nor for the marking of PDU Sets when the 5G-AN has not indicated its support. -/
abbrev markingNeedsTheAccess : Rule (Handling [.asksForL4s, .asksForPduSets]) where
  sources := [⟨"29.244", "5.38.1"⟩, ⟨"29.244", "5.38.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.due markingNeedsTheAccess.table = true
  demands x := x.done = false
  respected := ⟨.asksForL4s, [.outside3gppAccess], false⟩
  broken := ⟨.asksForPduSets, [.accessWithoutPduSets], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingNeedsTheAccess.watch : Watch markingNeedsTheAccess where read := observe (handlings [.asksForL4s, .asksForPduSets])

/-- What the rule below is about, and when. -/
def pduSetsMayFollowAHandover.table : List (RuleDeed × List Circumstance) := [(.stopsPduSets, [.handoverLosesPduSets]), (.asksForPduSets, [.handoverGainsPduSets])]
/-- After a handover, the SMF may stop the marking of PDU Sets if the new NG-RAN does not support it, or start it if only the new one does. -/
abbrev pduSetsMayFollowAHandover : Rule (Handling [.stopsPduSets, .asksForPduSets]) where
  sources := [⟨"29.244", "5.38.3"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.due pduSetsMayFollowAHandover.table = true
  demands x := x.done = true
  respected := ⟨.stopsPduSets, [.handoverLosesPduSets], true⟩
  broken := ⟨.asksForPduSets, [.handoverGainsPduSets], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduSetsMayFollowAHandover.watch : Watch pduSetsMayFollowAHandover where read := observe (handlings [.stopsPduSets, .asksForPduSets])

/-- To expedite the marked packets, the SMF provisions two PDRs, one with the Expedited Transfer Indication TRUE and one with FALSE, each with a QER; the QER of the first has the Reflective QoS Indication. -/
abbrev expeditedDataHaveTwoPdrs : Rule (GoalSeen [.expeditedData]) where
  sources := [⟨"29.244", "5.38.5.4"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids.length = 2 ∧ x.eachQer (fun _ => true) = true ∧ ((x.pdr 0).any fun p => (detection x.after p).bit 395 1 && (qersOf x.after p).any (·.elements.bit 123 1)) = true ∧ ((x.pdr 1).any fun p => (detection x.after p).bit 395 2) = true
  respected := wished .expeditedData [1, 2] [] [pdr 1 8 [fromSide 1, ie 395 [1]] [farId 1, qerId 1], pdr 2 9 [fromSide 1, ie 395 [2]] [farId 1, qerId 2], far 1 2, qer 1 [ie 123 [1]], qer 2 [ie 123 [1]]]
  broken := wished .expeditedData [1, 2] [] [pdr 1 8 [fromSide 1, ie 395 [1]] [farId 1, qerId 1], pdr 2 9 [fromSide 1, ie 395 [2]] [farId 1, qerId 2], far 1 2, qer 1, qer 2]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expeditedDataHaveTwoPdrs.watch : Watch expeditedDataHaveTwoPdrs where read := observe (goalsSeen [.expeditedData])

/-- The SMF may set the Reflective QoS Indication also in the QER of the PDR with FALSE. -/
abbrev othersMayBeReflectiveToo : Rule (GoalSeen [.expeditedData]) where
  sources := [⟨"29.244", "5.38.5.4"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := ((x.pdr 1).any fun p => (qersOf x.after p).any (·.elements.bit 123 1)) = true
  respected := wished .expeditedData [1, 2] [] [pdr 1 8 [fromSide 1, ie 395 [1]] [farId 1, qerId 1], pdr 2 9 [fromSide 1, ie 395 [2]] [farId 1, qerId 2], far 1 2, qer 1 [ie 123 [1]], qer 2 [ie 123 [1]]]
  broken := wished .expeditedData [1, 2] [] [pdr 1 8 [fromSide 1, ie 395 [1]] [farId 1, qerId 1], pdr 2 9 [fromSide 1, ie 395 [2]] [farId 1, qerId 2], far 1 2, qer 1 [ie 123 [1]], qer 2]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def othersMayBeReflectiveToo.watch : Watch othersMayBeReflectiveToo where read := observe (goalsSeen [.expeditedData])

/-! ## 5.38.7 Media related information over N6 -/

/-- To use the MoQ relay of the UPF, the SMF sends a MoQ Control Information with MQREI, and with MQRAI if it wants the address of the relay; to have PDU Sets marked from it, it sets the PDU Set marking indicator in the QER, and the Protocol Description of the downlink PDRs names MOQT. -/
abbrev moqRelayIsEnabled : Rule (GoalSeen [.moqRelaying]) where
  sources := [⟨"29.244", "5.38.7.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.request.bit 385 1 = true ∧ x.request.bit 385 2 = (x.value == [1]) ∧ (x.ids = [] ∨ x.eachDownlink (fun p => (detection x.after p).contents 334 |>.any fun o => ((elementsOf o).first 339).any (lowBits · == 3)) = true ∧ x.eachQer (·.bit 319 4) = true)
  respected := wished .moqRelaying [1] [1] [ie 385 [3], pdr 1 9 [fromSide 1, group 334 [ie 339 [3]]] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [8]]]
  broken := wished .moqRelaying [1] [1] [ie 385 [3], pdr 1 9 [fromSide 1] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [8]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moqRelayIsEnabled.watch : Watch moqRelayIsEnabled where read := observe (goalsSeen [.moqRelaying])

/-- To have the UPF connect to the proxy of the application server, the SMF provisions an uplink PDR whose FAR has an On-path N6 Connection Information with the method connect-UDP, and a downlink PDR with a QER for the marking; when the information comes in UDP options, the Protocol Description of the downlink PDR says so. -/
abbrev proxyIsReachedByConnectUdp : Rule (GoalSeen [.proxiedMedia]) where
  sources := [⟨"29.244", "5.38.7.3"⟩, ⟨"29.244", "5.38.7.4"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids.length = 2 ∧ ((x.pdr 0).any fun p => sideOf p == some 0 && (farsOf x.after p).any fun f => ((forwardingOf f).first 374).any fun o => (o.getD 0 0).toNat % 8 == 1) = true ∧ ((x.pdr 1).any fun p => (sideOf p == some 1 || sideOf p == some 2) && !(qersOf x.after p).isEmpty && (x.value != [1] || ((detection x.after p).contents 334).any fun o => ((elementsOf o).first 388).any (lowBits · == 1))) = true
  respected := wished .proxiedMedia [1, 2] [1] [pdr 1 9 [fromSide 0] [farId 1], pdr 2 9 [fromSide 1, group 334 [ie 388 [1]]] [farId 2, qerId 1], far 1 2 [group 4 [towards 1, ie 374 [0x11, 10, 9, 0, 7]]], far 2 2, qer 1 [ie 319 [8]]]
  broken := wished .proxiedMedia [1, 2] [1] [pdr 1 9 [fromSide 0] [farId 1], pdr 2 9 [fromSide 1] [farId 2, qerId 1], far 1 2 [group 4 [towards 1, ie 374 [0x11, 10, 9, 0, 7]]], far 2 2, qer 1 [ie 319 [8]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyIsReachedByConnectUdp.watch : Watch proxyIsReachedByConnectUdp where read := observe (goalsSeen [.proxiedMedia])

/-- When the SMF asks for it with MQRAI, the UPF gives the IP address of its MoQ relay in the response. -/
abbrev moqRelayAddressIsReturned : Rule SessionAccepted where
  sources := [⟨"29.244", "5.38.7.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.request.bit 385 2 = true
  demands x := (x.answer.inside 386).has 387 = true
  respected := { request := [(385, [3])], answer := [(19, [1]), (386, ie 387 [2, 10, 9, 0, 8])] }
  broken := { request := [(385, [3])], answer := [(19, [1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moqRelayAddressIsReturned.watch : Watch moqRelayAddressIsReturned where read := observe sessionsAccepted

/-- What the rule below is about, and when. -/
def upfMarksAndMeasures.table : List (RuleDeed × List Circumstance) := [(.measuresTheTraffic, [.trafficAsked]), (.usesTheGivenPeriodicity, [.jitterAsked, .periodicityGiven]), (.usesTheMeasuredPeriodicity, [.jitterAsked, .periodicityNotGiven]), (.readsTheCongestion, [.l4sAsked]), (.marksForL4s, [.l4sAsked]), (.identifiesPduSets, [.pduSetsAsked]), (.sendsPduSetInformation, [.pduSetsAsked]), (.givesTheUnmarkedImportance, [.pduSetsAsked, .outsidePduSets]), (.marksTheEndOfABurst, [.burstEndAsked]), (.sendsTheBurstSize, [.burstSizeAsked]), (.sendsTheNextBurst, [.nextBurstAsked]), (.detectsTheExpedited, [.expeditedPdrs])]
/-- The UPF does what the SMF has asked for: it measures the traffic parameters, and the N6 jitter with the DL Periodicity received or, without it, with the one measured; it follows the congestion told by the NG-RAN to mark for L4S; it identifies and marks PDU Sets, the end and the size of data bursts and the time to the next one; and it treats the packets to expedite by their own PDR. For the PDUs outside any PDU Set, the PDU Set Importance that the SMF gave takes the place of the one configured in the UPF. -/
abbrev upfMarksAndMeasures : Rule (Handling [.measuresTheTraffic, .usesTheGivenPeriodicity, .usesTheMeasuredPeriodicity, .readsTheCongestion, .marksForL4s, .identifiesPduSets, .sendsPduSetInformation, .givesTheUnmarkedImportance, .marksTheEndOfABurst, .sendsTheBurstSize, .sendsTheNextBurst, .detectsTheExpedited]) where
  sources := [⟨"29.244", "7.5.2.5"⟩, ⟨"29.244", "5.37.3"⟩, ⟨"29.244", "5.38.1"⟩, ⟨"29.244", "5.38.3"⟩, ⟨"29.244", "5.38.4.3"⟩, ⟨"29.244", "5.38.4.4"⟩, ⟨"29.244", "5.38.5.2"⟩, ⟨"29.244", "5.38.5.3"⟩, ⟨"29.244", "5.38.5.4"⟩, ⟨"23.501", "5.8.5.4"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.due upfMarksAndMeasures.table = true
  demands x := x.done = true
  respected := ⟨.measuresTheTraffic, [.trafficAsked], true⟩
  broken := ⟨.detectsTheExpedited, [.expeditedPdrs], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfMarksAndMeasures.watch : Watch upfMarksAndMeasures where read := observe (handlings [.measuresTheTraffic, .usesTheGivenPeriodicity, .usesTheMeasuredPeriodicity, .readsTheCongestion, .marksForL4s, .identifiesPduSets, .sendsPduSetInformation, .givesTheUnmarkedImportance, .marksTheEndOfABurst, .sendsTheBurstSize, .sendsTheNextBurst, .detectsTheExpedited])

/-- What the rule below is about, and when. -/
def upfServesMediaOverN6.table : List (RuleDeed × List Circumstance) := [(.takesMoqMetadata, [.moqEnabled, .pduSetsAsked]), (.findsUplinkByTheRelay, [.moqEnabled]), (.actsAsAnHttp3Client, [.proxyAsked]), (.keepsTheProxyMapping, [.proxyAsked])]
/-- With the MoQ relay enabled, the UPF finds the PDU Sets from the MoQ metadata and recognizes the uplink traffic by the address of the relay. Asked to connect to a proxy, it acts as an HTTP/3 client with connect-UDP, and keeps what maps the traffic to the PDU session. -/
abbrev upfServesMediaOverN6 : Rule (Handling [.takesMoqMetadata, .findsUplinkByTheRelay, .actsAsAnHttp3Client, .keepsTheProxyMapping]) where
  sources := [⟨"29.244", "5.38.7.2"⟩, ⟨"29.244", "5.38.7.3"⟩, ⟨"29.244", "5.38.7.4"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.due upfServesMediaOverN6.table = true
  demands x := x.done = true
  respected := ⟨.takesMoqMetadata, [.moqEnabled, .pduSetsAsked], true⟩
  broken := ⟨.keepsTheProxyMapping, [.proxyAsked], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfServesMediaOverN6.watch : Watch upfServesMediaOverN6 where read := observe (handlings [.takesMoqMetadata, .findsUplinkByTheRelay, .actsAsAnHttp3Client, .keepsTheProxyMapping])

/-- What the rule below is about, and when. -/
def markingStopsWhenAsked.table : List (RuleDeed × List Circumstance) := [(.measuresTheTraffic, [.trafficStopped]), (.marksForL4s, [.l4sStopped]), (.identifiesPduSets, [.pduSetsStopped]), (.sendsPduSetInformation, [.pduSetsStopped])]
/-- When the SMF stops the measurement of traffic parameters, the ECN marking for L4S or the marking of PDU Sets of a QoS flow, the UPF stops it. -/
abbrev markingStopsWhenAsked : Rule (Handling [.measuresTheTraffic, .marksForL4s, .identifiesPduSets, .sendsPduSetInformation]) where
  sources := [⟨"29.244", "5.37.2"⟩, ⟨"29.244", "5.38.1"⟩, ⟨"29.244", "5.38.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.due markingStopsWhenAsked.table = true
  demands x := x.done = false
  respected := ⟨.measuresTheTraffic, [.trafficStopped], false⟩
  broken := ⟨.sendsPduSetInformation, [.pduSetsStopped], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingStopsWhenAsked.watch : Watch markingStopsWhenAsked where read := observe (handlings [.measuresTheTraffic, .marksForL4s, .identifiesPduSets, .sendsPduSetInformation])

/-- When the traffic is encrypted from end to end, the UPF may get the information on PDU Sets and data bursts by an on-path signalling method over N6: MoQ, connect-UDP or UDP options. -/
abbrev n6SignallingMayHelp : Rule (Handling [.takesMediaInformationFromN6]) where
  sources := [⟨"29.244", "5.38.3"⟩, ⟨"29.244", "5.38.4.4"⟩, ⟨"29.244", "5.38.7.1"⟩, ⟨"23.501", "5.8.2.4.2"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := .encryptedMedia ∈ x.known
  demands x := x.done = true
  respected := ⟨.takesMediaInformationFromN6, [.encryptedMedia], true⟩
  broken := ⟨.takesMediaInformationFromN6, [.encryptedMedia], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n6SignallingMayHelp.watch : Watch n6SignallingMayHelp where read := observe (handlings [.takesMediaInformationFromN6])

end FiveG.Pfcp
