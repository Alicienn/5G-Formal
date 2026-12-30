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
  planeSays 7 "nf-consumer" .subscribesDirectly [.userDataUsage, .anyUeTarget] true,
  planeSays 8 "nf-consumer" .subscribesDirectly [.userDataUsage, .ipTargetWithoutArea] true,
  planeSays 9 "nf-consumer" .subscribesThroughSmf [.userDataUsage, .ipTargetWithArea] true,
  planeSays 10 "nf-consumer" .subscribesThroughSmf [.userDataUsage, .otherTarget] true,
  planeSays 11 "upf" .endsSubscriptions [.n4SessionReleased] true,
  planeSays 12 "upf" .notifiesTermination [.n4SessionReleased, .terminationIndicationReceived] true,
  planeSays 13 "upf" .reportsBeforeWindowEnds [.delayTolerant] true,
  planeSays 14 "upf" .sendsRemainingData [.n4SessionReleased, .remainingDataIndication] true,
  planeSays 15 "upf" .sendsRemainingData [.n4SessionReleased, .remainingDataByConfiguration] true,
  planeSays 16 "smf" .configuresQosMonitoring [] true,
  planeSays 17 "upf" .reportsMeasurementFailure [.noResultInPeriod, .failureApplies] true,
  planeSays 18 "upf" .reportsEachPeriod [.periodicReporting, .periodOver] true,
  planeSays 19 "upf" .reportsReachedThreshold [.eventTriggered, .resultReachesThreshold, .firstCrossing] true,
  planeSays 20 "upf" .sendsSubsequentReport [.eventTriggered, .resultReachesThreshold, .waitingTimeOver] true,
  planeSays 21 "upf" .reportsToTarget [.targetGiven] true,
  planeSays 22 "upf" .reportsToSmf [.targetGiven, .duplicateAsked] true,
  planeSays 23 "upf" .reportsToSmf [.noTargetGiven] true,
  planeSays 24 "upf" .forwardsDefaultFlowIndication [.defaultFlowIndicated, .notifyingReport] true,
  planeSays 25 "upf" .usesQosMonitoringReports [.reportToSmf] true,
  planeSays 26 "upf" .usesExposureNotify [.reportToOtherNf] true,
  planeSays 27 "upf" .reportsMeasurementFailure [.noResultInPeriod, .failureNotApplicable] false,
  planeSays 28 "upf" .reportsToSmf [.targetGiven, .noDuplicateAsked] false,
  planeSays 29 "upf" .sendsSubsequentReport [.eventTriggered, .withinWaitingTime] false,
  planeSays 30 "nf-consumer" .subscribesDirectly [.otherEvent] true,
  planeSays 31 "nf-consumer" .subscribesThroughSmf [.otherEvent] true,
  planeSays 32 "upf" .notifiesOfEndedSubscription [.n4SessionReleased] false,
  planeSays 33 "upf" .joinsReports [.severalReports, .concatenationAllowed] true
]

def exposureSubject1 : Subject where
  title := "23.501: exposure and QoS monitoring"
  members := [⟨exposureOptions.watch⟩, ⟨consumerShouldSubscribeDirectly.watch⟩, ⟨consumerElseGoesThroughSmf.watch⟩, ⟨upfEndsSubscriptionsAtRelease.watch⟩, ⟨remainingDataMayBeSent.watch⟩, ⟨smfMayMonitorQos.watch⟩, ⟨qosIsReportedAsSet.watch⟩, ⟨qosReportsStayWithinBounds.watch⟩, ⟨qosReportsShouldWait.watch⟩, ⟨otherEventsGoEitherWay.watch⟩, ⟨endedSubscriptionsAreSilent.watch⟩, ⟨reportsMayBeJoined.watch⟩]
  scenario := exposureCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def exposureCourse2 : List Event := [
  planeSays 1 "upf" .joinsReports [.severalReports, .concatenationNotAllowed] false,
  planeWrites 2 "upf" .terminationNotification [.terminationSent] [(.givenTarget, [273]), (.givenCorrelation, [277])] [(.notificationTarget, [273]), (.correlationId, [277]), (.terminationMark, [1])] true,
  planeWrites 3 "upf" .exposureNotification [.targetGiven] [(.givenTarget, [273]), (.givenCorrelation, [277])] [(.notificationTarget, [273]), (.correlationId, [277])] true,
  planeWrites 4 "nf-consumer" .suggestion [.delayTolerant] [] [(.reportingWindow, [249])] true,
  planeWrites 5 "upf" .reportTiming [.delayTolerant] [(.lastValidTime, [1251])] [(.sentAt, [251])] true,
  planeWrites 6 "smf" .monitoringRule [.srrQosMonitoring] [] [(.monitoredParameters, [263]), (.reportingPeriod, [265]), (.reportingFrequency, [267])] true,
  planeWrites 7 "smf" .monitoringRule [.srrQosMonitoring, .eventTriggered] [] [(.monitoredParameters, [263]), (.reportingPeriod, [265]), (.reportingFrequency, [267]), (.reportingThreshold, [269]), (.waitingTime, [271])] true,
  planeWrites 8 "smf" .monitoringRule [.srrQosMonitoring, .subscribedThroughSmf] [(.receivedSuggestion, [255]), (.receivedRemaining, [259])] [(.reportingSuggestion, [255]), (.remainingIndication, [259]), (.monitoredParameters, [263]), (.reportingPeriod, [265]), (.reportingFrequency, [267])] true
]

def exposureSubject2 : Subject where
  title := "23.501: exposure and QoS monitoring (2)"
  members := [⟨joiningNeedsTheSuggestion.watch⟩, ⟨consumerIsNotifiedWhereItAsked.watch⟩, ⟨delayHasItsWindow.watch⟩, ⟨delayedReportIsInTime.watch⟩, ⟨monitoringRuleSaysHowToReport.watch⟩]
  scenario := exposureCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
