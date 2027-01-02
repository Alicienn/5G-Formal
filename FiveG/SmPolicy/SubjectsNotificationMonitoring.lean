import FiveG.SmPolicy.NotificationMonitoring

/-! The subjects of `FiveG/SmPolicy/NotificationMonitoring.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def notificationMonitoringQosMonitoringOfThePcfSubject : Subject where
  title := "5G session policies: monitoring and services of the notification: qoS monitoring of the PCF"
  members := [⟨pcfMayHaveQosMonitored.watch⟩, ⟨monitoringHasItsDecision.watch⟩, ⟨monitoringDataSayWhatToMeasure.watch⟩, ⟨monitoringParametersNeedTheirFeature.watch⟩,
    ⟨directReportsHaveTheirTarget.watch⟩, ⟨monitoringMayHaveMore.watch⟩]
  scenario := courseOfPolicyDeed 1 pcfMayHaveQosMonitored.respected ++ courseOfPolicyValue 2 monitoringHasItsDecision.respected ++ courseOfPolicyValue 3 monitoringDataSayWhatToMeasure.respected ++
    courseOfPolicyValue 4 monitoringParametersNeedTheirFeature.respected ++ courseOfPolicyValue 5 directReportsHaveTheirTarget.respected ++
    courseOfPolicyValue 6 monitoringMayHaveMore.respected
  together := Or.inr (by decide +kernel)

def notificationMonitoringQosMonitoringOfTheSmfSubject : Subject where
  title := "5G session policies: monitoring and services of the notification: qoS monitoring of the SMF"
  members := [⟨smfHasQosMonitored.watch⟩, ⟨monitoringIsTakenBack.watch⟩, ⟨unusedMonitoringDataMayGo.watch⟩, ⟨senderOfReportsIsChosenAnew.watch⟩, ⟨reportsKeepATarget.watch⟩,
    ⟨endedDirectReportsLeaveNoTarget.watch⟩, ⟨reportsToThePcfHaveTheirTrigger.watch⟩, ⟨triggerGoesWithTheReports.watch⟩, ⟨smfEndsTheDirectNotification.watch⟩]
  scenario := courseOfPolicyDeed 1 smfHasQosMonitored.respected ++ courseOfPolicyValue 2 monitoringIsTakenBack.respected ++ courseOfPolicyDeed 3 unusedMonitoringDataMayGo.respected ++
    courseOfPolicyDeed 4 senderOfReportsIsChosenAnew.respected ++ courseOfPolicyValue 5 reportsKeepATarget.respected ++ courseOfPolicyValue 6 endedDirectReportsLeaveNoTarget.respected ++
    courseOfPolicyValue 7 reportsToThePcfHaveTheirTrigger.respected ++ courseOfPolicyDeed 8 triggerGoesWithTheReports.respected ++ courseOfPolicyDeed 9 smfEndsTheDirectNotification.respected
  together := Or.inr (by decide +kernel)

def notificationMonitoringSlicesPowerSavingOffloadingSubject : Subject where
  title := "5G session policies: monitoring and services of the notification: slices, power saving, offloading"
  members := [⟨sliceControlMayBeCheckedLater.watch⟩, ⟨sliceDataRateIsControlledLater.watch⟩, ⟨sliceUsageControlMayChange.watch⟩, ⟨offloadingPoliciesMayChange.watch⟩,
    ⟨laterPoliciesStayInTheirCase.watch⟩, ⟨periodicityIsPassedOn.watch⟩, ⟨trafficParametersMayBeMeasured.watch⟩, ⟨measuredParametersHaveTheirReport.watch⟩, ⟨smfServesPowerSaving.watch⟩]
  scenario := courseOfPolicyDeed 1 sliceControlMayBeCheckedLater.respected ++ courseOfPolicyDeed 2 sliceDataRateIsControlledLater.respected ++
    courseOfPolicyValue 3 sliceUsageControlMayChange.respected ++ courseOfPolicyValue 4 offloadingPoliciesMayChange.respected ++
    courseOfPolicyValue 5 laterPoliciesStayInTheirCase.respected ++ courseOfPolicyValue 6 periodicityIsPassedOn.respected ++ courseOfPolicyValue 7 trafficParametersMayBeMeasured.respected ++
    courseOfPolicyValue 8 measuredParametersHaveTheirReport.respected ++ courseOfPolicyDeed 9 smfServesPowerSaving.respected
  together := Or.inr (by decide +kernel)

def notificationMonitoringDevicesAndHealthSubject : Subject where
  title := "5G session policies: monitoring and services of the notification: devices and health"
  members := [⟨deviceChangesReachTheRules.watch⟩, ⟨smfFollowsTheDeviceRules.watch⟩, ⟨healthOfTheCoreIsAskedFor.watch⟩, ⟨recoveryIsCheckedAndPutFirst.watch⟩, ⟨healthOfTheCoreIsAnswered.watch⟩,
    ⟨lostSessionIsReported.watch⟩]
  scenario := courseOfPolicyDeed 1 deviceChangesReachTheRules.respected ++ courseOfPolicyDeed 2 smfFollowsTheDeviceRules.respected ++ courseOfPolicyValue 3 healthOfTheCoreIsAskedFor.respected ++
    courseOfPolicyDeed 4 recoveryIsCheckedAndPutFirst.respected ++ courseOfPolicyValue 5 healthOfTheCoreIsAnswered.respected ++ courseOfPolicyMessage 6 lostSessionIsReported.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
