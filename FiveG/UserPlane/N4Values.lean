import FiveG.UserPlane.N4Events

/-! The rules of 23.502 4.4 about the values in the N4 messages and records of the SMF and the UPF. -/
namespace FiveG.UserPlane

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def newSessionIdIsGiven.table : List (Entry N4Message N4Item N4Case) := [(.establishmentRequest, [.sessionNeeded], [], [.avoids .n4SessionId .n4SessionIdsInUse]), (.establishmentRequest, [.sessionNeeded, .hrSboSession], [], [.copies .supi .supiOfUe, .copies .dnn .hplmnDnn, .copies .snssai .hplmnSnssai, .has .hrSboMark])]
/-- The N4 session establishment request has an N4 Session ID that the SMF uses for no other session. That of a V-SMF for HR-SBO also has the SUPI, the DNN and the S-NSSAI of the HPLMN, and says that the PDU session works in this mode. -/
abbrev newSessionIdIsGiven : Rule (Writing N4Message N4Item N4Case [.establishmentRequest]) where
  sources := [⟨"23.502", "4.4.1.2"⟩, ⟨"23.501", "5.8.5.1"⟩]
  strength := .must
  actors := ["SMF", "V-SMF"]
  applies x := x.called newSessionIdIsGiven.table = true ∧ x.sent = true
  demands x := x.fits newSessionIdIsGiven.table = true
  respected := ⟨.establishmentRequest, [.sessionNeeded], [(.n4SessionIdsInUse, [5013])], [(.n4SessionId, [11])], true⟩
  broken := ⟨.establishmentRequest, [.sessionNeeded], [(.n4SessionIdsInUse, [5013])], [(.n4SessionId, [5013])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSessionIdIsGiven.watch : Watch newSessionIdIsGiven where read := n4Writings [.establishmentRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def sliceIsInTheRequest.table : List (Entry N4Message N4Item N4Case) := [(.establishmentRequest, [.establishingN4Session, .upfSupportsExposure], [], [.has .dnn, .has .snssai])]
/-- The request to a UPF that supports the Nupf_EventExposure service has the DNN and the S-NSSAI. -/
abbrev sliceIsInTheRequest : Rule (Writing N4Message N4Item N4Case [.establishmentRequest]) where
  sources := [⟨"23.502", "4.4.1.2"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.called sliceIsInTheRequest.table = true ∧ x.sent = true
  demands x := x.fits sliceIsInTheRequest.table = true
  respected := ⟨.establishmentRequest, [.establishingN4Session, .upfSupportsExposure], [], [(.dnn, [27]), (.snssai, [29])], true⟩
  broken := ⟨.establishmentRequest, [.establishingN4Session, .upfSupportsExposure], [], [(.snssai, [29])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceIsInTheRequest.watch : Watch sliceIsInTheRequest where read := n4Writings [.establishmentRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def sessionIdIsKept.table : List (Entry N4Message N4Item N4Case) := [(.n4SessionRecord, [.establishingN4Session], [], [.copies .n4SessionId .assignedSessionId])]
/-- Both nodes store the N4 Session ID assigned. -/
abbrev sessionIdIsKept : Rule (Writing N4Message N4Item N4Case [.n4SessionRecord]) where
  sources := [⟨"23.502", "4.4.1.2"⟩, ⟨"23.501", "5.8.5.2"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called sessionIdIsKept.table = true
  demands x := x.sent = true ∧ x.fits sessionIdIsKept.table = true
  respected := ⟨.n4SessionRecord, [.establishingN4Session], [(.assignedSessionId, [11])], [(.n4SessionId, [11])], true⟩
  broken := ⟨.n4SessionRecord, [.establishingN4Session], [(.assignedSessionId, [11])], [(.n4SessionId, [12])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionIdIsKept.watch : Watch sessionIdIsKept where read := n4Writings [.n4SessionRecord]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def sessionRelationIsKept.table : List (Entry N4Message N4Item N4Case) := [(.sessionRelation, [.establishingN4Session], [], [.copies .n4SessionId .assignedSessionId, .copies .pduSession .servedPduSession])]
/-- The SMF stores to which PDU session of the UE the N4 Session ID belongs. -/
abbrev sessionRelationIsKept : Rule (Writing N4Message N4Item N4Case [.sessionRelation]) where
  sources := [⟨"23.502", "4.4.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called sessionRelationIsKept.table = true
  demands x := x.sent = true ∧ x.fits sessionRelationIsKept.table = true
  respected := ⟨.sessionRelation, [.establishingN4Session], [(.assignedSessionId, [11]), (.servedPduSession, [19])], [(.n4SessionId, [11]), (.pduSession, [19])], true⟩
  broken := ⟨.sessionRelation, [.establishingN4Session], [(.assignedSessionId, [11]), (.servedPduSession, [19])], [(.n4SessionId, [12]), (.pduSession, [19])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRelationIsKept.watch : Watch sessionRelationIsKept where read := n4Writings [.sessionRelation]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def sessionIsFoundByItsId.table : List (Entry N4Message N4Item N4Case) := [(.contextFound, [.modificationRequestReceived], [], [.copies .n4SessionId .receivedSessionId]), (.contextFound, [.releaseRequestReceived], [], [.copies .n4SessionId .receivedSessionId]), (.contextFound, [.sessionReportReceived], [], [.copies .n4SessionId .receivedSessionId])]
/-- The node finds the N4 session context of a modification or release request, or of a session report, by the N4 Session ID in it. -/
abbrev sessionIsFoundByItsId : Rule (Writing N4Message N4Item N4Case [.contextFound]) where
  sources := [⟨"23.502", "4.4.1.3"⟩, ⟨"23.502", "4.4.1.4"⟩, ⟨"23.502", "4.4.2.2"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called sessionIsFoundByItsId.table = true ∧ x.sent = true
  demands x := x.fits sessionIsFoundByItsId.table = true
  respected := ⟨.contextFound, [.modificationRequestReceived], [(.receivedSessionId, [11])], [(.n4SessionId, [11])], true⟩
  broken := ⟨.contextFound, [.modificationRequestReceived], [(.receivedSessionId, [11])], [(.n4SessionId, [12])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionIsFoundByItsId.watch : Watch sessionIsFoundByItsId where read := n4Writings [.contextFound]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def nwdafIsNamed.table : List (Entry N4Message N4Item N4Case) := [(.establishmentResponse, [.nwdafUsed], [], [.copies .nwdafInstance .servingNwdaf, .covers .analyticsIds .usedAnalyticsIds])]
/-- A UPF that uses an NWDAF gives in its response the instance ID of the one that serves the UE, with the Analytics IDs used there. -/
abbrev nwdafIsNamed : Rule (Writing N4Message N4Item N4Case [.establishmentResponse]) where
  sources := [⟨"23.502", "4.4.1.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called nwdafIsNamed.table = true ∧ x.sent = true
  demands x := x.fits nwdafIsNamed.table = true
  respected := ⟨.establishmentResponse, [.nwdafUsed], [(.usedAnalyticsIds, [41, 1041]), (.servingNwdaf, [37])], [(.analyticsIds, [41, 1041]), (.nwdafInstance, [37])], true⟩
  broken := ⟨.establishmentResponse, [.nwdafUsed], [(.usedAnalyticsIds, [41, 1041]), (.servingNwdaf, [37])], [(.analyticsIds, [41, 1041]), (.nwdafInstance, [38])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwdafIsNamed.watch : Watch nwdafIsNamed where read := n4Writings [.establishmentResponse]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def sessionReportSaysWhatWasSeen.table : List (Entry N4Message N4Item N4Case) := [(.sessionReport, [.detectionRequested, .trafficStarts], [], [.copies .n4SessionId .assignedSessionId, .copies .pdrId .pdrConcerned]), (.sessionReport, [.detectionRequested, .trafficStops], [], [.copies .n4SessionId .assignedSessionId, .copies .pdrId .pdrConcerned]), (.sessionReport, [.discardDetectionRequested, .firstDiscardAfterBuffering], [], [.copies .n4SessionId .assignedSessionId, .copies .pdrId .pdrConcerned]), (.sessionReport, [.bufferedDetectionRequested, .firstBuffered], [], [.copies .n4SessionId .assignedSessionId, .copies .pdrId .pdrConcerned]), (.sessionReport, [.firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers], [], [.copies .n4SessionId .assignedSessionId, .copies .qosFlow .qosFlowOfPacket]), (.sessionReport, [.firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers, .ipSession], [], [.copies .dscp .dscpOfPacket]), (.sessionReport, [.n6MeasurementRequested], [.firstDownlinkOfFlow], [.copies .n4SessionId .assignedSessionId, .copies .qosFlow .qosFlowAsked, .has .jitterRange, .copies .periodicity .periodicityFound])]
/-- The N4 session report has the N4 Session ID, and what was detected: the rule ID of the PDR for the start or stop of traffic and for downlink traffic discarded or buffered; the QoS flow of the first downlink packet, with its DSCP for an IP session; the QoS flow with its N6 jitter range, and the periodicity if it is to be reported. -/
abbrev sessionReportSaysWhatWasSeen : Rule (Writing N4Message N4Item N4Case [.sessionReport]) where
  sources := [⟨"23.502", "4.4.2.2"⟩, ⟨"23.501", "5.8.5.15"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called sessionReportSaysWhatWasSeen.table = true ∧ x.sent = true
  demands x := x.fits sessionReportSaysWhatWasSeen.table = true
  respected := ⟨.sessionReport, [.detectionRequested, .trafficStarts], [(.assignedSessionId, [11]), (.pdrConcerned, [45])], [(.n4SessionId, [11]), (.pdrId, [45])], true⟩
  broken := ⟨.sessionReport, [.detectionRequested, .trafficStarts], [(.assignedSessionId, [11]), (.pdrConcerned, [45])], [(.n4SessionId, [12]), (.pdrId, [45])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReportSaysWhatWasSeen.watch : Watch sessionReportSaysWhatWasSeen where read := n4Writings [.sessionReport]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def nodeReportSaysWhatWasSeen.table : List (Entry N4Message N4Item N4Case) := [(.nodeReport, [.informationOfNoSession], [], [.has .eventName, .copies .upfId .ownUpfId, .copies .networkInstance .ownNetworkInstance, .copies .dnn .ownDnn, .copies .snssai .ownSnssai]), (.nodeReport, [.informationOfNoSession, .driftDetected], [], [.copies .timeDomain .driftingDomain, .copies .timeOffset .measuredOffset, .copies .rateRatio .measuredRatio]), (.nodeReport, [.informationOfNoSession, .n6DelayDue], [], [.copies .n6Delay .measuredN6Delay, .copies .endpointAddress .measuredEndpoint])]
/-- The N4 Report has the name of the event and the ID of the UPF, and the Network Instance, DNN and S-NSSAI that it has for it. For a clock drift, it has the number of the external domain, the time offset and the cumulative rate ratio; for the N6 delay, the measurement and the address of the endpoint. -/
abbrev nodeReportSaysWhatWasSeen : Rule (Writing N4Message N4Item N4Case [.nodeReport]) where
  sources := [⟨"23.502", "4.4.3.4"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called nodeReportSaysWhatWasSeen.table = true
  demands x := x.sent = true ∧ x.fits nodeReportSaysWhatWasSeen.table = true
  respected := ⟨.nodeReport, [.informationOfNoSession], [(.ownUpfId, [65]), (.ownNetworkInstance, [93]), (.ownDnn, [27]), (.ownSnssai, [29])], [(.upfId, [65]), (.networkInstance, [93]), (.dnn, [27]), (.snssai, [29]), (.eventName, [117])], true⟩
  broken := ⟨.nodeReport, [.informationOfNoSession], [(.ownUpfId, [65]), (.ownNetworkInstance, [93]), (.ownDnn, [27]), (.ownSnssai, [29])], [(.upfId, [65]), (.networkInstance, [93]), (.dnn, [27]), (.snssai, [29])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nodeReportSaysWhatWasSeen.watch : Watch nodeReportSaysWhatWasSeen where read := n4Writings [.nodeReport]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def smfNamesItselfInTheAck.table : List (Entry N4Message N4Item N4Case) := [(.nodeReportAck, [.nodeReportReceived], [], [.copies .smfId .ownSmfId])]
/-- The N4 report ACK has the ID of the SMF. -/
abbrev smfNamesItselfInTheAck : Rule (Writing N4Message N4Item N4Case [.nodeReportAck]) where
  sources := [⟨"23.502", "4.4.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfNamesItselfInTheAck.table = true ∧ x.sent = true
  demands x := x.fits smfNamesItselfInTheAck.table = true
  respected := ⟨.nodeReportAck, [.nodeReportReceived], [(.ownSmfId, [69])], [(.smfId, [69])], true⟩
  broken := ⟨.nodeReportAck, [.nodeReportReceived], [(.ownSmfId, [69])], [(.smfId, [70])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfNamesItselfInTheAck.watch : Watch smfNamesItselfInTheAck where read := n4Writings [.nodeReportAck]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def driftCoversEveryDomain.table : List (Entry N4Message N4Item N4Case) := [(.driftReport, [.driftAskedWithoutDomain], [], [.covers .timeDomain .connectedDomains])]
/-- The clock drift that was asked without a Time domain number is reported for all the domains to which the UPF is connected. -/
abbrev driftCoversEveryDomain : Rule (Writing N4Message N4Item N4Case [.driftReport]) where
  sources := [⟨"23.502", "4.4.3.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called driftCoversEveryDomain.table = true
  demands x := x.sent = true ∧ x.fits driftCoversEveryDomain.table = true
  respected := ⟨.driftReport, [.driftAskedWithoutDomain], [(.connectedDomains, [73, 1073])], [(.timeDomain, [73, 1073])], true⟩
  broken := ⟨.driftReport, [.driftAskedWithoutDomain], [(.connectedDomains, [73, 1073])], [(.timeDomain, [73, 1074])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def driftCoversEveryDomain.watch : Watch driftCoversEveryDomain where read := n4Writings [.driftReport]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def homeSmfLearnsOfThePause.table : List (Entry N4Message N4Item N4Case) := [(.chargingUpdate, [.pausing, .homeRouted], [], [.has .startPauseMark])]
/-- In home routed roaming, the V-SMF that triggers the pause of charging sends the H-SMF the Start Pause of Charging indication. -/
abbrev homeSmfLearnsOfThePause : Rule (Writing N4Message N4Item N4Case [.chargingUpdate]) where
  sources := [⟨"23.502", "4.4.4"⟩]
  strength := .must
  actors := ["V-SMF"]
  applies x := x.called homeSmfLearnsOfThePause.table = true
  demands x := x.sent = true ∧ x.fits homeSmfLearnsOfThePause.table = true
  respected := ⟨.chargingUpdate, [.pausing, .homeRouted], [], [(.startPauseMark, [1])], true⟩
  broken := ⟨.chargingUpdate, [.pausing, .homeRouted], [], [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeSmfLearnsOfThePause.watch : Watch homeSmfLearnsOfThePause where read := n4Writings [.chargingUpdate]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def pfdRequestNamesTheApplication.table : List (Entry N4Message N4Item N4Case) := [(.pfdRequest, [.cachingTimerExpired, .noActiveRule], [], [.copies .appId .appIdConcerned]), (.pfdRequest, [.pfdUpdateReceived, .activeRuleInUpf], [], [.copies .appId .appIdConcerned, .copies .pfds .pfdsKnown]), (.pfdRequest, [.pccRuleForNewAppId], [], [.copies .appId .appIdConcerned, .copies .pfds .pfdsKnown])]
/-- The PFD management request has the Application Identifier concerned, with the PFDs that the SMF has for it when it provides them. -/
abbrev pfdRequestNamesTheApplication : Rule (Writing N4Message N4Item N4Case [.pfdRequest]) where
  sources := [⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called pfdRequestNamesTheApplication.table = true
  demands x := x.sent = true ∧ x.fits pfdRequestNamesTheApplication.table = true
  respected := ⟨.pfdRequest, [.cachingTimerExpired, .noActiveRule], [(.appIdConcerned, [105])], [(.appId, [105])], true⟩
  broken := ⟨.pfdRequest, [.cachingTimerExpired, .noActiveRule], [(.appIdConcerned, [105])], [(.appId, [106])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdRequestNamesTheApplication.watch : Watch pfdRequestNamesTheApplication where read := n4Writings [.pfdRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def qosReportGoesToItsTarget.table : List (Entry N4Message N4Item N4Case) := [(.passedQosReport, [.qosReportReceived], [], [.copies .targetNf .targetOfPccRule])]
/-- The SMF sends a QoS monitoring report to the target NF that the PCC rule names. -/
abbrev qosReportGoesToItsTarget : Rule (Writing N4Message N4Item N4Case [.passedQosReport]) where
  sources := [⟨"23.502", "4.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called qosReportGoesToItsTarget.table = true ∧ x.sent = true
  demands x := x.fits qosReportGoesToItsTarget.table = true
  respected := ⟨.passedQosReport, [.qosReportReceived], [(.targetOfPccRule, [113])], [(.targetNf, [113])], true⟩
  broken := ⟨.passedQosReport, [.qosReportReceived], [(.targetOfPccRule, [113])], [(.targetNf, [114])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosReportGoesToItsTarget.watch : Watch qosReportGoesToItsTarget where read := n4Writings [.passedQosReport]

end FiveG.UserPlane
