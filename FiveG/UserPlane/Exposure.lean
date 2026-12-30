import FiveG.UserPlane.PlaneEvents

/-! The rules of 23.501 5.8.2.17 and 5.8.2.18: exposure of data by the UPF over a service based interface, and QoS monitoring of a QoS flow. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def exposureOptions.table : List (Line PlaneDeed PlaneCase) := [(.exposesEvents, [], []), (.registersExposure, [.supportsExposure], []), (.givesReportingSuggestion, [], []), (.exposesPrivateAddress, [], []), (.givesPrivateAddress, [.naptDeployed, .nefAsksPrivateAddress], []), (.givesPublicAddress, [.natDeployed, .subscribeAsksPublicAddress], [])]
/-- The UPF may expose information through its UPF Event Exposure service, and when it supports it may register the services and Event IDs in the NRF; a subscription may carry Reporting suggestion information; the UPF may expose UE information through Nupf_GetUEPrivateIPaddrAndIdentifiers, give the NEF the 5GC address behind a public address and port when it has NAPT, and give a public address and port on subscription when it has NAT. -/
abbrev exposureOptions : Rule (Conduct PlaneDeed PlaneCase [.exposesEvents, .registersExposure, .givesReportingSuggestion, .exposesPrivateAddress, .givesPrivateAddress, .givesPublicAddress]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .may
  actors := ["UPF", "AF", "NEF", "TSCTSF", "SMF", "NWDAF", "DCCF", "MFAF"]
  applies x := x.called exposureOptions.table = true
  demands x := x.done = true
  respected := ⟨.exposesEvents, [], true⟩
  broken := ⟨.exposesEvents, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exposureOptions.watch : Watch exposureOptions where read := planeConducts [.exposesEvents, .registersExposure, .givesReportingSuggestion, .exposesPrivateAddress, .givesPrivateAddress, .givesPublicAddress]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def consumerShouldSubscribeDirectly.table : List (Line PlaneDeed PlaneCase) := [(.subscribesDirectly, [.userDataUsage, .anyUeTarget], []), (.subscribesDirectly, [.userDataUsage, .ipTargetWithoutArea], [])]
/-- For User Data Usage events, the consumer subscribes to the UPF directly when the target is any UE, or a UE IP address without AoI, BSSID, SSID nor DNAI. -/
abbrev consumerShouldSubscribeDirectly : Rule (Conduct PlaneDeed PlaneCase [.subscribesDirectly]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .should
  actors := ["NF consumer", "AF", "NEF", "NWDAF", "DCCF", "MFAF"]
  applies x := x.called consumerShouldSubscribeDirectly.table = true
  demands x := x.done = true
  respected := ⟨.subscribesDirectly, [.userDataUsage, .anyUeTarget], true⟩
  broken := ⟨.subscribesDirectly, [.userDataUsage, .anyUeTarget], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerShouldSubscribeDirectly.watch : Watch consumerShouldSubscribeDirectly where read := planeConducts [.subscribesDirectly]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def consumerElseGoesThroughSmf.table : List (Line PlaneDeed PlaneCase) := [(.subscribesThroughSmf, [.userDataUsage, .ipTargetWithArea], [.anyUeTarget]), (.subscribesThroughSmf, [.userDataUsage, .otherTarget], [])]
/-- For User Data Usage events with another target, or with a UE IP address and an AoI, BSSID, SSID or DNAI, the consumer subscribes through the SMF. -/
abbrev consumerElseGoesThroughSmf : Rule (Conduct PlaneDeed PlaneCase [.subscribesThroughSmf]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .must
  actors := ["NF consumer", "AF", "NEF", "NWDAF", "DCCF", "MFAF"]
  applies x := x.called consumerElseGoesThroughSmf.table = true
  demands x := x.done = true
  respected := ⟨.subscribesThroughSmf, [.userDataUsage, .ipTargetWithArea], true⟩
  broken := ⟨.subscribesThroughSmf, [.userDataUsage, .ipTargetWithArea], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerElseGoesThroughSmf.watch : Watch consumerElseGoesThroughSmf where read := planeConducts [.subscribesThroughSmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfEndsSubscriptionsAtRelease.table : List (Line PlaneDeed PlaneCase) := [(.endsSubscriptions, [.n4SessionReleased], []), (.notifiesTermination, [.n4SessionReleased, .terminationIndicationReceived], []), (.reportsBeforeWindowEnds, [.delayTolerant], [])]
/-- The release of the N4 session ends the subscriptions for its UE: the UPF notifies the consumer of this if it got the Subscription termination reporting indication. A delay tolerant report is sent before its window ends. -/
abbrev upfEndsSubscriptionsAtRelease : Rule (Conduct PlaneDeed PlaneCase [.endsSubscriptions, .notifiesTermination, .reportsBeforeWindowEnds]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called upfEndsSubscriptionsAtRelease.table = true
  demands x := x.done = true
  respected := ⟨.endsSubscriptions, [.n4SessionReleased], true⟩
  broken := ⟨.endsSubscriptions, [.n4SessionReleased], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfEndsSubscriptionsAtRelease.watch : Watch upfEndsSubscriptionsAtRelease where read := planeConducts [.endsSubscriptions, .notifiesTermination, .reportsBeforeWindowEnds]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def remainingDataMayBeSent.table : List (Line PlaneDeed PlaneCase) := [(.sendsRemainingData, [.n4SessionReleased, .remainingDataIndication], []), (.sendsRemainingData, [.n4SessionReleased, .remainingDataByConfiguration], [])]
/-- At the release of the N4 session, the UPF may report to the consumer the data not yet sent, when it got the Remaining data reporting indication or its configuration asks for it. -/
abbrev remainingDataMayBeSent : Rule (Conduct PlaneDeed PlaneCase [.sendsRemainingData]) where
  sources := [⟨"23.501", "5.8.2.17"⟩, ⟨"23.501", "5.8.2.18"⟩]
  strength := .may
  actors := ["UPF"]
  applies x := x.called remainingDataMayBeSent.table = true
  demands x := x.done = true
  respected := ⟨.sendsRemainingData, [.n4SessionReleased, .remainingDataIndication], true⟩
  broken := ⟨.sendsRemainingData, [.n4SessionReleased, .remainingDataIndication], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remainingDataMayBeSent.watch : Watch remainingDataMayBeSent where read := planeConducts [.sendsRemainingData]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMayMonitorQos.table : List (Line PlaneDeed PlaneCase) := [(.configuresQosMonitoring, [], [])]
/-- The SMF may have the UPF monitor the QoS of a QoS flow and report, through a Session Reporting Rule. -/
abbrev smfMayMonitorQos : Rule (Conduct PlaneDeed PlaneCase [.configuresQosMonitoring]) where
  sources := [⟨"23.501", "5.8.2.18"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMayMonitorQos.table = true
  demands x := x.done = true
  respected := ⟨.configuresQosMonitoring, [], true⟩
  broken := ⟨.configuresQosMonitoring, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayMonitorQos.watch : Watch smfMayMonitorQos where read := planeConducts [.configuresQosMonitoring]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def qosIsReportedAsSet.table : List (Line PlaneDeed PlaneCase) := [(.reportsMeasurementFailure, [.noResultInPeriod, .failureApplies], [.failureNotApplicable]), (.reportsEachPeriod, [.periodicReporting, .periodOver], []), (.reportsReachedThreshold, [.eventTriggered, .resultReachesThreshold, .firstCrossing], []), (.sendsSubsequentReport, [.eventTriggered, .resultReachesThreshold, .waitingTimeOver], [.withinWaitingTime]), (.reportsToTarget, [.targetGiven], []), (.reportsToSmf, [.targetGiven, .duplicateAsked], [.noDuplicateAsked]), (.reportsToSmf, [.noTargetGiven], [.targetGiven]), (.forwardsDefaultFlowIndication, [.defaultFlowIndicated, .notifyingReport], []), (.usesQosMonitoringReports, [.reportToSmf], []), (.usesExposureNotify, [.reportToOtherNf], [])]
/-- The UPF reports a measurement failure when no result comes in the period, for a parameter to which this applies; reports at the end of each period when periodic; when event triggered, reports when the result first reaches the threshold, and goes on reporting such results once the waiting time is over; sends the reports to the Target of reporting, to the SMF as well with the Duplicated notification information, and to the SMF without a target; passes on the default QoS rule indication; and uses QoS Monitoring Reports towards the SMF and Nupf_EventExposure_Notify towards another NF. -/
abbrev qosIsReportedAsSet : Rule (Conduct PlaneDeed PlaneCase [.reportsMeasurementFailure, .reportsEachPeriod, .reportsReachedThreshold, .sendsSubsequentReport, .reportsToTarget, .reportsToSmf, .forwardsDefaultFlowIndication, .usesQosMonitoringReports, .usesExposureNotify]) where
  sources := [⟨"23.501", "5.8.2.18"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called qosIsReportedAsSet.table = true
  demands x := x.done = true
  respected := ⟨.reportsMeasurementFailure, [.noResultInPeriod, .failureApplies], true⟩
  broken := ⟨.reportsMeasurementFailure, [.noResultInPeriod, .failureApplies], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosIsReportedAsSet.watch : Watch qosIsReportedAsSet where read := planeConducts [.reportsMeasurementFailure, .reportsEachPeriod, .reportsReachedThreshold, .sendsSubsequentReport, .reportsToTarget, .reportsToSmf, .forwardsDefaultFlowIndication, .usesQosMonitoringReports, .usesExposureNotify]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def qosReportsStayWithinBounds.table : List (Line PlaneDeed PlaneCase) := [(.reportsMeasurementFailure, [.noResultInPeriod, .failureNotApplicable], [.failureApplies]), (.reportsToSmf, [.targetGiven, .noDuplicateAsked], [.duplicateAsked])]
/-- The UPF reports no measurement failure for a parameter to which this does not apply, and does not send the SMF the reports that go to a target without the Duplicated notification information. -/
abbrev qosReportsStayWithinBounds : Rule (Conduct PlaneDeed PlaneCase [.reportsMeasurementFailure, .reportsToSmf]) where
  sources := [⟨"23.501", "5.8.2.18"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called qosReportsStayWithinBounds.table = true
  demands x := x.done = false
  respected := ⟨.reportsMeasurementFailure, [.noResultInPeriod, .failureNotApplicable], false⟩
  broken := ⟨.reportsMeasurementFailure, [.noResultInPeriod, .failureNotApplicable], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosReportsStayWithinBounds.watch : Watch qosReportsStayWithinBounds where read := planeConducts [.reportsMeasurementFailure, .reportsToSmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def qosReportsShouldWait.table : List (Line PlaneDeed PlaneCase) := [(.sendsSubsequentReport, [.eventTriggered, .withinWaitingTime], [.waitingTimeOver])]
/-- During the Minimum waiting time, the UPF sends no further report. -/
abbrev qosReportsShouldWait : Rule (Conduct PlaneDeed PlaneCase [.sendsSubsequentReport]) where
  sources := [⟨"23.501", "5.8.2.18"⟩]
  strength := .should
  actors := ["UPF"]
  applies x := x.called qosReportsShouldWait.table = true
  demands x := x.done = false
  respected := ⟨.sendsSubsequentReport, [.eventTriggered, .withinWaitingTime], false⟩
  broken := ⟨.sendsSubsequentReport, [.eventTriggered, .withinWaitingTime], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosReportsShouldWait.watch : Watch qosReportsShouldWait where read := planeConducts [.sendsSubsequentReport]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def otherEventsGoEitherWay.table : List (Line PlaneDeed PlaneCase) := [(.subscribesDirectly, [.otherEvent], [.userDataUsage]), (.subscribesThroughSmf, [.otherEvent], [.userDataUsage])]
/-- For other events of the UPF than those of User Data Usage, a consumer may subscribe directly or through the SMF. -/
abbrev otherEventsGoEitherWay : Rule (Conduct PlaneDeed PlaneCase [.subscribesDirectly, .subscribesThroughSmf]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .may
  actors := ["NF consumer", "AF", "NEF", "NWDAF", "DCCF", "MFAF"]
  applies x := x.called otherEventsGoEitherWay.table = true
  demands x := x.done = true
  respected := ⟨.subscribesDirectly, [.otherEvent], true⟩
  broken := ⟨.subscribesDirectly, [.otherEvent], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherEventsGoEitherWay.watch : Watch otherEventsGoEitherWay where read := planeConducts [.subscribesDirectly, .subscribesThroughSmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def endedSubscriptionsAreSilent.table : List (Line PlaneDeed PlaneCase) := [(.notifiesOfEndedSubscription, [.n4SessionReleased], [])]
/-- After the release of the N4 session, the UPF sends no more event notifications for the subscriptions that ended with it, but the notification of their end and the data not yet sent. -/
abbrev endedSubscriptionsAreSilent : Rule (Conduct PlaneDeed PlaneCase [.notifiesOfEndedSubscription]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called endedSubscriptionsAreSilent.table = true
  demands x := x.done = false
  respected := ⟨.notifiesOfEndedSubscription, [.n4SessionReleased], false⟩
  broken := ⟨.notifiesOfEndedSubscription, [.n4SessionReleased], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedSubscriptionsAreSilent.watch : Watch endedSubscriptionsAreSilent where read := planeConducts [.notifiesOfEndedSubscription]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def reportsMayBeJoined.table : List (Line PlaneDeed PlaneCase) := [(.joinsReports, [.severalReports, .concatenationAllowed], [.concatenationNotAllowed])]
/-- The UPF may put several reports of one event to one endpoint in the same message when the Reporting suggestion information allows it. -/
abbrev reportsMayBeJoined : Rule (Conduct PlaneDeed PlaneCase [.joinsReports]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .may
  actors := ["UPF"]
  applies x := x.called reportsMayBeJoined.table = true
  demands x := x.done = true
  respected := ⟨.joinsReports, [.severalReports, .concatenationAllowed], true⟩
  broken := ⟨.joinsReports, [.severalReports, .concatenationAllowed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsMayBeJoined.watch : Watch reportsMayBeJoined where read := planeConducts [.joinsReports]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def joiningNeedsTheSuggestion.table : List (Line PlaneDeed PlaneCase) := [(.joinsReports, [.severalReports, .concatenationNotAllowed], [.concatenationAllowed])]
/-- It does not join them when the Reporting suggestion information does not allow it. -/
abbrev joiningNeedsTheSuggestion : Rule (Conduct PlaneDeed PlaneCase [.joinsReports]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called joiningNeedsTheSuggestion.table = true
  demands x := x.done = false
  respected := ⟨.joinsReports, [.severalReports, .concatenationNotAllowed], false⟩
  broken := ⟨.joinsReports, [.severalReports, .concatenationNotAllowed], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def joiningNeedsTheSuggestion.watch : Watch joiningNeedsTheSuggestion where read := planeConducts [.joinsReports]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def consumerIsNotifiedWhereItAsked.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.terminationNotification, [.terminationSent], [], [.has .terminationMark, .copies .notificationTarget .givenTarget, .copies .correlationId .givenCorrelation]), (.exposureNotification, [.targetGiven], [], [.copies .notificationTarget .givenTarget, .copies .correlationId .givenCorrelation])]
/-- The notification of the end of a subscription has the termination indication and goes to the target address of the consumer with its correlation ID; so do the QoS monitoring reports to the NF of the Target of reporting. -/
abbrev consumerIsNotifiedWhereItAsked : Rule (Writing PlaneMessage PlaneItem PlaneCase [.terminationNotification, .exposureNotification]) where
  sources := [⟨"23.501", "5.8.2.17"⟩, ⟨"23.501", "5.8.2.18"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called consumerIsNotifiedWhereItAsked.table = true ∧ x.sent = true
  demands x := x.fits consumerIsNotifiedWhereItAsked.table = true
  respected := ⟨.terminationNotification, [.terminationSent], [(.givenTarget, [273]), (.givenCorrelation, [277])], [(.notificationTarget, [273]), (.correlationId, [277]), (.terminationMark, [1])], true⟩
  broken := ⟨.terminationNotification, [.terminationSent], [(.givenTarget, [273]), (.givenCorrelation, [277])], [(.notificationTarget, [273]), (.correlationId, [277])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerIsNotifiedWhereItAsked.watch : Watch consumerIsNotifiedWhereItAsked where read := planeWritings [.terminationNotification, .exposureNotification]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def delayHasItsWindow.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.suggestion, [.delayTolerant], [], [.has .reportingWindow])]
/-- Reporting suggestion information that says delay tolerant also has the Reporting window. -/
abbrev delayHasItsWindow : Rule (Writing PlaneMessage PlaneItem PlaneCase [.suggestion]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .must
  actors := ["NF consumer", "SMF"]
  applies x := x.called delayHasItsWindow.table = true ∧ x.sent = true
  demands x := x.fits delayHasItsWindow.table = true
  respected := ⟨.suggestion, [.delayTolerant], [], [(.reportingWindow, [249])], true⟩
  broken := ⟨.suggestion, [.delayTolerant], [], [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayHasItsWindow.watch : Watch delayHasItsWindow where read := planeWritings [.suggestion]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def delayedReportIsInTime.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.reportTiming, [.delayTolerant], [], [.has .sentAt, .below .sentAt .lastValidTime])]
/-- The report is sent before the last valid time of the window. -/
abbrev delayedReportIsInTime : Rule (Writing PlaneMessage PlaneItem PlaneCase [.reportTiming]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called delayedReportIsInTime.table = true ∧ x.sent = true
  demands x := x.fits delayedReportIsInTime.table = true
  respected := ⟨.reportTiming, [.delayTolerant], [(.lastValidTime, [1251])], [(.sentAt, [251])], true⟩
  broken := ⟨.reportTiming, [.delayTolerant], [(.lastValidTime, [1251])], [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayedReportIsInTime.watch : Watch delayedReportIsInTime where read := planeWritings [.reportTiming]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def monitoringRuleSaysHowToReport.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.monitoringRule, [.srrQosMonitoring], [], [.has .monitoredParameters, .has .reportingPeriod, .has .reportingFrequency]), (.monitoringRule, [.srrQosMonitoring, .eventTriggered], [], [.has .reportingThreshold, .has .waitingTime]), (.monitoringRule, [.srrQosMonitoring, .subscribedThroughSmf], [], [.copies .reportingSuggestion .receivedSuggestion, .copies .remainingIndication .receivedRemaining])]
/-- The Session Reporting Rule for QoS monitoring has the parameters to monitor, the Reporting period and the Reporting frequency, and, when event triggered, the thresholds and the Minimum waiting time. It has the Reporting suggestion information and the Remaining data reporting indication that a consumer gave in its subscription through the SMF. -/
abbrev monitoringRuleSaysHowToReport : Rule (Writing PlaneMessage PlaneItem PlaneCase [.monitoringRule]) where
  sources := [⟨"23.501", "5.8.2.18"⟩, ⟨"23.501", "5.8.5.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called monitoringRuleSaysHowToReport.table = true ∧ x.sent = true
  demands x := x.fits monitoringRuleSaysHowToReport.table = true
  respected := ⟨.monitoringRule, [.srrQosMonitoring], [], [(.monitoredParameters, [263]), (.reportingPeriod, [265]), (.reportingFrequency, [267])], true⟩
  broken := ⟨.monitoringRule, [.srrQosMonitoring], [], [(.reportingPeriod, [265]), (.reportingFrequency, [267])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringRuleSaysHowToReport.watch : Watch monitoringRuleSaysHowToReport where read := planeWritings [.monitoringRule]

end FiveG.UserPlane
