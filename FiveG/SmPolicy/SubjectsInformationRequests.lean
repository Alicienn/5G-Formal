import FiveG.SmPolicy.InformationRequests

/-! The subjects of `FiveG/SmPolicy/InformationRequests.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def informationRequestsSubject1 : Subject where
  title := "5G session policies: requests for information and usage monitoring: requests on PCC rules, part 1"
  members := [⟨ruleDataRequestsHaveTheirParts.watch⟩, ⟨requestsNameTheirPccRules.watch⟩, ⟨ruleDataMayBeAskedFor.watch⟩, ⟨removalResultsNeedTheirFeature.watch⟩, ⟨wholeSessionIdentifierIsEnough.watch⟩,
    ⟨accessInformationIsAskedForTheAf.watch⟩, ⟨quietRulesMayUseKnownQos.watch⟩]
  scenario := courseOfPolicyValue 1 ruleDataRequestsHaveTheirParts.respected ++ courseOfPolicyValue 2 requestsNameTheirPccRules.respected ++ courseOfPolicyDeed 3 ruleDataMayBeAskedFor.respected ++
    courseOfPolicyDeed 4 removalResultsNeedTheirFeature.respected ++ courseOfPolicyDeed 5 wholeSessionIdentifierIsEnough.respected ++ courseOfPolicyDeed 6 accessInformationIsAskedForTheAf.respected ++
    courseOfPolicyDeed 7 quietRulesMayUseKnownQos.respected
  together := Or.inr (by decide +kernel)

def informationRequestsSubject2 : Subject where
  title := "5G session policies: requests for information and usage monitoring: requests on PCC rules, part 2"
  members := [⟨quietRulesSignalNoFilter.watch⟩]
  scenario := courseOfPolicyValue 1 quietRulesSignalNoFilter.respected
  together := Or.inr (by decide +kernel)

def informationRequestsSubject3 : Subject where
  title := "5G session policies: requests for information and usage monitoring: what is monitored, part 1"
  members := [⟨usageMayBeMonitored.watch⟩, ⟨usageNeedsItsFeature.watch⟩, ⟨usageMonitoringHasItsTrigger.watch⟩, ⟨usageTriggerStays.watch⟩, ⟨thresholdsHaveTheirPlace.watch⟩,
    ⟨volumeIsLimitedInOneWay.watch⟩, ⟨firstThresholdsAreInTheDecision.watch⟩]
  scenario := courseOfPolicyDeed 1 usageMayBeMonitored.respected ++ courseOfPolicyDeed 2 usageNeedsItsFeature.respected ++ courseOfPolicyValue 3 usageMonitoringHasItsTrigger.respected ++
    courseOfPolicyDeed 4 usageTriggerStays.respected ++ courseOfPolicyValue 5 thresholdsHaveTheirPlace.respected ++ courseOfPolicyValue 6 volumeIsLimitedInOneWay.respected ++
    courseOfPolicyValue 7 firstThresholdsAreInTheDecision.respected
  together := Or.inr (by decide +kernel)

def informationRequestsSubject4 : Subject where
  title := "5G session policies: requests for information and usage monitoring: what is monitored, part 2"
  members := [⟨instancesAreReferredTo.watch⟩, ⟨excludedRulesAreListed.watch⟩]
  scenario := courseOfPolicyValue 1 instancesAreReferredTo.respected ++ courseOfPolicyValue 2 excludedRulesAreListed.respected
  together := Or.inr (by decide +kernel)

def informationRequestsSubject5 : Subject where
  title := "5G session policies: requests for information and usage monitoring: how usage is measured"
  members := [⟨usageIsMeasured.watch⟩, ⟨earlyReportsForgetTheMonitoringTime.watch⟩, ⟨allowedUsageIsReset.watch⟩]
  scenario := courseOfPolicyDeed 1 usageIsMeasured.respected ++ courseOfPolicyDeed 2 earlyReportsForgetTheMonitoringTime.respected ++ courseOfPolicyDeed 3 allowedUsageIsReset.respected
  together := Or.inr (by decide +kernel)

def informationRequestsSubject6 : Subject where
  title := "5G session policies: requests for information and usage monitoring: the end of monitoring and reports on request, part 1"
  members := [⟨monitoringMayBeDisabled.watch⟩, ⟨monitoringEndsInAKnownWay.watch⟩, ⟨disabledUsageIsReportedLast.watch⟩, ⟨usageMayBeAskedForAtOnce.watch⟩, ⟨usageRequestsHaveTheirInstances.watch⟩,
    ⟨usageInHandIsNotAskedFor.watch⟩, ⟨replacedSlicesAreMonitored.watch⟩]
  scenario := courseOfPolicyDeed 1 monitoringMayBeDisabled.respected ++ courseOfPolicyDeed 2 monitoringEndsInAKnownWay.respected ++ courseOfPolicyDeed 3 disabledUsageIsReportedLast.respected ++
    courseOfPolicyDeed 4 usageMayBeAskedForAtOnce.respected ++ courseOfPolicyValue 5 usageRequestsHaveTheirInstances.respected ++ courseOfPolicyValue 6 usageInHandIsNotAskedFor.respected ++
    courseOfPolicyDeed 7 replacedSlicesAreMonitored.respected
  together := Or.inr (by decide +kernel)

def informationRequestsSubject7 : Subject where
  title := "5G session policies: requests for information and usage monitoring: the end of monitoring and reports on request, part 2"
  members := [⟨replacedSlicesMayBeMonitored.watch⟩]
  scenario := courseOfPolicyDeed 1 replacedSlicesMayBeMonitored.respected
  together := Or.inr (by decide +kernel)

def informationRequestsSubject8 : Subject where
  title := "5G session policies: requests for information and usage monitoring: presence reporting areas, part 1"
  members := [⟨presenceMayBeFollowed.watch⟩, ⟨presenceRequestsHaveTheirAreas.watch⟩, ⟨areasForOneUeHaveTheirElements.watch⟩, ⟨areaSetsAreOnlyNamed.watch⟩, ⟨areasAreChangedByTheirIdentity.watch⟩,
    ⟨areasAreNotTooMany.watch⟩, ⟨unsupportedAreasAreRemoved.watch⟩]
  scenario := courseOfPolicyDeed 1 presenceMayBeFollowed.respected ++ courseOfPolicyValue 2 presenceRequestsHaveTheirAreas.respected ++
    courseOfPolicyValue 3 areasForOneUeHaveTheirElements.respected ++ courseOfPolicyValue 4 areaSetsAreOnlyNamed.respected ++ courseOfPolicyValue 5 areasAreChangedByTheirIdentity.respected ++
    courseOfPolicyValue 6 areasAreNotTooMany.respected ++ courseOfPolicyValue 7 unsupportedAreasAreRemoved.respected
  together := Or.inr (by decide +kernel)

def informationRequestsSubject9 : Subject where
  title := "5G session policies: requests for information and usage monitoring: presence reporting areas, part 2"
  members := [⟨presenceIsFollowedInTheAmf.watch⟩]
  scenario := courseOfPolicyDeed 1 presenceIsFollowedInTheAmf.respected
  together := Or.inr (by decide +kernel)

def informationRequestsSubject10 : Subject where
  title := "5G session policies: requests for information and usage monitoring: reflective QoS, part 1"
  members := [⟨reflectiveQosMayBeEnabled.watch⟩, ⟨reflectiveQosHasItsConditions.watch⟩, ⟨reflectiveQosIsInTheQosData.watch⟩, ⟨reflectiveFlowsGoBothWays.watch⟩, ⟨reflectiveQosIsApplied.watch⟩,
    ⟨matchAllRulesAreNotReflective.watch⟩, ⟨reflectiveQosIsDisabled.watch⟩]
  scenario := courseOfPolicyDeed 1 reflectiveQosMayBeEnabled.respected ++ courseOfPolicyDeed 2 reflectiveQosHasItsConditions.respected ++ courseOfPolicyValue 3 reflectiveQosIsInTheQosData.respected ++
    courseOfPolicyDeed 4 reflectiveFlowsGoBothWays.respected ++ courseOfPolicyDeed 5 reflectiveQosIsApplied.respected ++ courseOfPolicyValue 6 matchAllRulesAreNotReflective.respected ++
    courseOfPolicyDeed 7 reflectiveQosIsDisabled.respected
  together := Or.inr (by decide +kernel)

def informationRequestsSubject11 : Subject where
  title := "5G session policies: requests for information and usage monitoring: reflective QoS, part 2"
  members := [⟨disabledReflectiveQosIsFalse.watch⟩, ⟨disabledReflectiveQosMayChangeMore.watch⟩]
  scenario := courseOfPolicyValue 1 disabledReflectiveQosIsFalse.respected ++ courseOfPolicyDeed 2 disabledReflectiveQosMayChangeMore.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
