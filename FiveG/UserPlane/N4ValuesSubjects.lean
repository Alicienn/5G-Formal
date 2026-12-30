import FiveG.UserPlane.N4Values

/-! The rules of `N4Values.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def n4ValuesCourse1 : List Event := [
  n4Writes 1 "smf" .establishmentRequest [.sessionNeeded] [(.n4SessionIdsInUse, [5013])] [(.n4SessionId, [11])] true,
  n4Writes 2 "smf" .establishmentRequest [.sessionNeeded, .hrSboSession] [(.supiOfUe, [23]), (.hplmnDnn, [27]), (.hplmnSnssai, [29]), (.n4SessionIdsInUse, [5013])] [(.supi, [23]), (.dnn, [27]), (.snssai, [29]), (.n4SessionId, [11]), (.hrSboMark, [1])] true,
  n4Writes 3 "smf" .establishmentRequest [.establishingN4Session, .upfSupportsExposure] [] [(.dnn, [27]), (.snssai, [29])] true,
  n4Writes 4 "smf" .n4SessionRecord [.establishingN4Session] [(.assignedSessionId, [11])] [(.n4SessionId, [11])] true,
  n4Writes 5 "smf" .sessionRelation [.establishingN4Session] [(.assignedSessionId, [11]), (.servedPduSession, [19])] [(.n4SessionId, [11]), (.pduSession, [19])] true,
  n4Writes 6 "smf" .contextFound [.modificationRequestReceived] [(.receivedSessionId, [11])] [(.n4SessionId, [11])] true,
  n4Writes 7 "smf" .contextFound [.releaseRequestReceived] [(.receivedSessionId, [11])] [(.n4SessionId, [11])] true,
  n4Writes 8 "smf" .contextFound [.sessionReportReceived] [(.receivedSessionId, [11])] [(.n4SessionId, [11])] true,
  n4Writes 9 "upf" .establishmentResponse [.nwdafUsed] [(.usedAnalyticsIds, [41, 1041]), (.servingNwdaf, [37])] [(.analyticsIds, [41, 1041]), (.nwdafInstance, [37])] true,
  n4Writes 10 "upf" .sessionReport [.detectionRequested, .trafficStarts] [(.assignedSessionId, [11]), (.pdrConcerned, [45])] [(.n4SessionId, [11]), (.pdrId, [45])] true,
  n4Writes 11 "upf" .sessionReport [.detectionRequested, .trafficStops] [(.assignedSessionId, [11]), (.pdrConcerned, [45])] [(.n4SessionId, [11]), (.pdrId, [45])] true,
  n4Writes 12 "upf" .sessionReport [.discardDetectionRequested, .firstDiscardAfterBuffering] [(.assignedSessionId, [11]), (.pdrConcerned, [45])] [(.n4SessionId, [11]), (.pdrId, [45])] true,
  n4Writes 13 "upf" .sessionReport [.bufferedDetectionRequested, .firstBuffered] [(.assignedSessionId, [11]), (.pdrConcerned, [45])] [(.n4SessionId, [11]), (.pdrId, [45])] true,
  n4Writes 14 "upf" .sessionReport [.firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers] [(.assignedSessionId, [11]), (.qosFlowOfPacket, [49])] [(.n4SessionId, [11]), (.qosFlow, [49])] true,
  n4Writes 15 "upf" .sessionReport [.firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers, .ipSession] [(.assignedSessionId, [11]), (.qosFlowOfPacket, [49]), (.dscpOfPacket, [53])] [(.n4SessionId, [11]), (.qosFlow, [49]), (.dscp, [53])] true,
  n4Writes 16 "upf" .sessionReport [.n6MeasurementRequested] [(.assignedSessionId, [11]), (.qosFlowAsked, [49]), (.periodicityFound, [59])] [(.n4SessionId, [11]), (.qosFlow, [49]), (.periodicity, [59]), (.jitterRange, [57])] true,
  n4Writes 17 "upf" .nodeReport [.informationOfNoSession] [(.ownUpfId, [65]), (.ownNetworkInstance, [93]), (.ownDnn, [27]), (.ownSnssai, [29])] [(.upfId, [65]), (.networkInstance, [93]), (.dnn, [27]), (.snssai, [29]), (.eventName, [117])] true,
  n4Writes 18 "upf" .nodeReport [.informationOfNoSession, .driftDetected] [(.ownUpfId, [65]), (.ownNetworkInstance, [93]), (.ownDnn, [27]), (.ownSnssai, [29]), (.driftingDomain, [73]), (.measuredOffset, [77]), (.measuredRatio, [81])] [(.upfId, [65]), (.networkInstance, [93]), (.dnn, [27]), (.snssai, [29]), (.timeDomain, [73]), (.timeOffset, [77]), (.rateRatio, [81]), (.eventName, [117])] true,
  n4Writes 19 "upf" .nodeReport [.informationOfNoSession, .n6DelayDue] [(.ownUpfId, [65]), (.ownNetworkInstance, [93]), (.ownDnn, [27]), (.ownSnssai, [29]), (.measuredN6Delay, [85]), (.measuredEndpoint, [89])] [(.upfId, [65]), (.networkInstance, [93]), (.dnn, [27]), (.snssai, [29]), (.n6Delay, [85]), (.endpointAddress, [89]), (.eventName, [117])] true,
  n4Writes 20 "smf" .nodeReportAck [.nodeReportReceived] [(.ownSmfId, [69])] [(.smfId, [69])] true,
  n4Writes 21 "upf" .driftReport [.driftAskedWithoutDomain] [(.connectedDomains, [73, 1073])] [(.timeDomain, [73, 1073])] true,
  n4Writes 22 "v-smf" .chargingUpdate [.pausing, .homeRouted] [] [(.startPauseMark, [1])] true,
  n4Writes 23 "smf" .pfdRequest [.cachingTimerExpired, .noActiveRule] [(.appIdConcerned, [105])] [(.appId, [105])] true,
  n4Writes 24 "smf" .pfdRequest [.pfdUpdateReceived, .activeRuleInUpf] [(.appIdConcerned, [105]), (.pfdsKnown, [109])] [(.appId, [105]), (.pfds, [109])] true,
  n4Writes 25 "smf" .pfdRequest [.pccRuleForNewAppId] [(.appIdConcerned, [105]), (.pfdsKnown, [109])] [(.appId, [105]), (.pfds, [109])] true
]

def n4ValuesSubject1 : Subject where
  title := "23.502: contents of the N4 messages"
  members := [⟨newSessionIdIsGiven.watch⟩, ⟨sliceIsInTheRequest.watch⟩, ⟨sessionIdIsKept.watch⟩, ⟨sessionRelationIsKept.watch⟩, ⟨sessionIsFoundByItsId.watch⟩, ⟨nwdafIsNamed.watch⟩, ⟨sessionReportSaysWhatWasSeen.watch⟩, ⟨nodeReportSaysWhatWasSeen.watch⟩, ⟨smfNamesItselfInTheAck.watch⟩, ⟨driftCoversEveryDomain.watch⟩, ⟨homeSmfLearnsOfThePause.watch⟩, ⟨pfdRequestNamesTheApplication.watch⟩]
  scenario := n4ValuesCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def n4ValuesCourse2 : List Event := [
  n4Writes 1 "smf" .passedQosReport [.qosReportReceived] [(.targetOfPccRule, [113])] [(.targetNf, [113])] true
]

def n4ValuesSubject2 : Subject where
  title := "23.502: contents of the N4 messages (2)"
  members := [⟨qosReportGoesToItsTarget.watch⟩]
  scenario := n4ValuesCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
