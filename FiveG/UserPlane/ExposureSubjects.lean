import FiveG.UserPlane.Exposure

/-! The rules of `Exposure.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def exposureCourse1 : List Event := [
  planeSays 1 "upf" .exposesEvents [] true,
  planeSays 2 "upf" .registersExposure [.supportsExposure] true,
  planeSays 3 "upf" .givesReportingSuggestion [] true,
  planeSays 4 "upf" .exposesPrivateAddress [] true,
  planeSays 5 "upf" .givesPrivateAddress [.naptDeployed, .nefAsksPrivateAddress] true,
  planeSays 6 "upf" .givesPublicAddress [.natDeployed, .subscribeAsksPublicAddress] true,
  planeSays 7 "nf-consumer" .subscribesDirectly [.anyUeTarget] true,
  planeSays 8 "nf-consumer" .subscribesDirectly [.ipTargetWithoutArea] true,
  planeSays 9 "nf-consumer" .subscribesThroughSmf [.ipTargetWithArea] true,
  planeSays 10 "nf-consumer" .subscribesThroughSmf [.otherTarget] true,
  planeSays 11 "upf" .notifiesTermination [.n4SessionReleased, .terminationIndicationReceived] true,
  planeSays 12 "upf" .reportsBeforeWindowEnds [.delayTolerant] true,
  planeSays 13 "upf" .sendsRemainingData [.n4SessionReleased, .remainingDataIndication] true,
  planeSays 14 "upf" .sendsRemainingData [.n4SessionReleased, .remainingDataByConfiguration] true,
  planeSays 15 "smf" .configuresQosMonitoring [] true,
  planeSays 16 "upf" .reportsMeasurementFailure [.noResultInPeriod, .failureApplies] true,
  planeSays 17 "upf" .reportsEachPeriod [.periodicReporting, .periodOver] true,
  planeSays 18 "upf" .reportsReachedThreshold [.eventTriggered, .resultReachesThreshold, .firstCrossing] true,
  planeSays 19 "upf" .sendsSubsequentReport [.eventTriggered, .resultReachesThreshold, .waitingTimeOver] true,
  planeSays 20 "upf" .reportsToTarget [.targetGiven] true,
  planeSays 21 "upf" .reportsToSmf [.targetGiven, .duplicateAsked] true,
  planeSays 22 "upf" .reportsToSmf [.noTargetGiven] true,
  planeSays 23 "upf" .forwardsDefaultFlowIndication [.defaultFlowIndicated, .notifyingReport] true,
  planeSays 24 "upf" .usesQosMonitoringReports [.reportToSmf] true,
  planeSays 25 "upf" .usesExposureNotify [.reportToOtherNf] true,
  planeSays 26 "upf" .reportsMeasurementFailure [.noResultInPeriod, .failureNotApplicable] false,
  planeSays 27 "upf" .reportsToSmf [.targetGiven, .noDuplicateAsked] false,
  planeSays 28 "upf" .sendsSubsequentReport [.eventTriggered, .withinWaitingTime] false
]

def exposureSubject1 : Subject where
  title := "23.501: exposure and QoS monitoring"
  members := [⟨exposureOptions.watch⟩, ⟨consumerShouldSubscribeDirectly.watch⟩, ⟨consumerElseGoesThroughSmf.watch⟩, ⟨upfEndsSubscriptionsAtRelease.watch⟩, ⟨remainingDataMayBeSent.watch⟩, ⟨smfMayMonitorQos.watch⟩, ⟨qosIsReportedAsSet.watch⟩, ⟨qosReportsStayWithinBounds.watch⟩, ⟨qosReportsShouldWait.watch⟩]
  scenario := exposureCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
