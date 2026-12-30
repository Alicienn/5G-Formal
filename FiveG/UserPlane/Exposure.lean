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
def consumerShouldSubscribeDirectly.table : List (Line PlaneDeed PlaneCase) := [(.subscribesDirectly, [.anyUeTarget], []), (.subscribesDirectly, [.ipTargetWithoutArea], [])]
/-- For User Data Usage events, the consumer subscribes to the UPF directly when the target is any UE, or a UE IP address without AoI, BSSID, SSID nor DNAI. -/
abbrev consumerShouldSubscribeDirectly : Rule (Conduct PlaneDeed PlaneCase [.subscribesDirectly]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .should
  actors := ["NF consumer", "AF", "NEF", "NWDAF", "DCCF", "MFAF"]
  applies x := x.called consumerShouldSubscribeDirectly.table = true
  demands x := x.done = true
  respected := ⟨.subscribesDirectly, [.anyUeTarget], true⟩
  broken := ⟨.subscribesDirectly, [.anyUeTarget], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerShouldSubscribeDirectly.watch : Watch consumerShouldSubscribeDirectly where read := planeConducts [.subscribesDirectly]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def consumerElseGoesThroughSmf.table : List (Line PlaneDeed PlaneCase) := [(.subscribesThroughSmf, [.ipTargetWithArea], [.anyUeTarget]), (.subscribesThroughSmf, [.otherTarget], [])]
/-- In the other cases, the consumer subscribes through the SMF. -/
abbrev consumerElseGoesThroughSmf : Rule (Conduct PlaneDeed PlaneCase [.subscribesThroughSmf]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .must
  actors := ["NF consumer", "AF", "NEF", "NWDAF", "DCCF", "MFAF"]
  applies x := x.called consumerElseGoesThroughSmf.table = true
  demands x := x.done = true
  respected := ⟨.subscribesThroughSmf, [.ipTargetWithArea], true⟩
  broken := ⟨.subscribesThroughSmf, [.ipTargetWithArea], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerElseGoesThroughSmf.watch : Watch consumerElseGoesThroughSmf where read := planeConducts [.subscribesThroughSmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfEndsSubscriptionsAtRelease.table : List (Line PlaneDeed PlaneCase) := [(.notifiesTermination, [.n4SessionReleased, .terminationIndicationReceived], []), (.reportsBeforeWindowEnds, [.delayTolerant], [])]
/-- At the release of the N4 session, a UPF that got the Subscription termination reporting indication notifies the consumer of the end of its subscription; a delay tolerant report is sent before its window ends. -/
abbrev upfEndsSubscriptionsAtRelease : Rule (Conduct PlaneDeed PlaneCase [.notifiesTermination, .reportsBeforeWindowEnds]) where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called upfEndsSubscriptionsAtRelease.table = true
  demands x := x.done = true
  respected := ⟨.notifiesTermination, [.n4SessionReleased, .terminationIndicationReceived], true⟩
  broken := ⟨.notifiesTermination, [.n4SessionReleased, .terminationIndicationReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfEndsSubscriptionsAtRelease.watch : Watch upfEndsSubscriptionsAtRelease where read := planeConducts [.notifiesTermination, .reportsBeforeWindowEnds]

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

end FiveG.UserPlane
