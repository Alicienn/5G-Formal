import FiveG.SmPolicy.Objects
import FiveG.SmPolicy.Shared
import FiveG.SmPolicy.Requests
import FiveG.SmPolicy.Reports
import FiveG.SmPolicy.Decisions
import FiveG.SmPolicy.Rules
import FiveG.SmPolicy.DecisionData

/-! The subjects of the session policy control service on its data types. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy
open FiveG.Sbi

def requestObjectsSubject : Subject where
  title := "5G session policies: objects of requests"
  members := [⟨requestObjectsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfRequestsAreGiven.watch⟩, ⟨attributesOfRequestsStayInTheirCase.watch⟩, ⟨attributesOfRequestsMayBeGivenInTheirCase.watch⟩,
    ⟨optionalAttributesOfRequestsMayBeGiven.watch⟩, ⟨attributesOfRequestsSayWhatIsKnown.watch⟩]
  scenario := courseOfPolicyValue 1 requestObjectsHaveTheirAttributes.respected ++ courseOfPolicyValue 2 neededAttributesOfRequestsAreGiven.respected ++
    courseOfPolicyValue 3 attributesOfRequestsStayInTheirCase.respected ++ courseOfPolicyValue 4 attributesOfRequestsMayBeGivenInTheirCase.respected ++
    courseOfPolicyValue 5 optionalAttributesOfRequestsMayBeGiven.respected ++ courseOfPolicyValue 6 attributesOfRequestsSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def reportObjectsSubject : Subject where
  title := "5G session policies: objects of reports"
  members := [⟨reportObjectsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfReportsAreGiven.watch⟩, ⟨attributesOfReportsStayInTheirCase.watch⟩, ⟨attributesOfReportsMayBeGivenInTheirCase.watch⟩,
    ⟨optionalAttributesOfReportsMayBeGiven.watch⟩, ⟨attributesOfReportsSayWhatIsKnown.watch⟩]
  scenario := courseOfPolicyValue 1 reportObjectsHaveTheirAttributes.respected ++ courseOfPolicyValue 2 neededAttributesOfReportsAreGiven.respected ++
    courseOfPolicyValue 3 attributesOfReportsStayInTheirCase.respected ++ courseOfPolicyValue 4 attributesOfReportsMayBeGivenInTheirCase.respected ++
    courseOfPolicyValue 5 optionalAttributesOfReportsMayBeGiven.respected ++ courseOfPolicyValue 6 attributesOfReportsSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def decisionObjectsSubject : Subject where
  title := "5G session policies: objects of decisions"
  members := [⟨decisionObjectsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfDecisionsAreGiven.watch⟩, ⟨attributesOfDecisionsStayInTheirCase.watch⟩, ⟨optionalAttributesOfDecisionsMayBeGiven.watch⟩,
    ⟨attributesOfDecisionsSayWhatIsKnown.watch⟩]
  scenario := courseOfPolicyValue 1 decisionObjectsHaveTheirAttributes.respected ++ courseOfPolicyValue 2 neededAttributesOfDecisionsAreGiven.respected ++
    courseOfPolicyValue 3 attributesOfDecisionsStayInTheirCase.respected ++ courseOfPolicyValue 4 optionalAttributesOfDecisionsMayBeGiven.respected ++
    courseOfPolicyValue 5 attributesOfDecisionsSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def decisionDataObjectsSubject : Subject where
  title := "5G session policies: objects of decision data"
  members := [⟨decisionDataObjectsHaveTheirAttributes.watch⟩, ⟨neededDecisionDataAreGiven.watch⟩, ⟨decisionDataStayInTheirCase.watch⟩, ⟨decisionDataMayBeGivenInTheirCase.watch⟩,
    ⟨optionalDecisionDataMayBeGiven.watch⟩, ⟨decisionDataSayWhatIsKnown.watch⟩]
  scenario := courseOfPolicyValue 1 decisionDataObjectsHaveTheirAttributes.respected ++ courseOfPolicyValue 2 neededDecisionDataAreGiven.respected ++ courseOfPolicyValue 3 decisionDataStayInTheirCase.respected ++
    courseOfPolicyValue 4 decisionDataMayBeGivenInTheirCase.respected ++ courseOfPolicyValue 5 optionalDecisionDataMayBeGiven.respected ++ courseOfPolicyValue 6 decisionDataSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def policyAgreementSubject : Subject where
  title := "5G session policies: attributes that go together"
  members := [⟨requestAttributesAgree.watch⟩, ⟨decisionAttributesAgree.watch⟩]
  scenario := courseOfPolicyValue 1 requestAttributesAgree.respected ++ courseOfPolicyValue 2 decisionAttributesAgree.respected
  together := Or.inr (by decide +kernel)

def policyFlagsSubject : Subject where
  title := "5G session policies: what flags and values mean"
  members := [⟨flagsOfReportsSayWhatIsMeant.watch⟩, ⟨flagsOfReportsAreUnderstood.watch⟩, ⟨flagsOfRulesSayWhatIsMeant.watch⟩, ⟨flagsOfRulesAreUnderstood.watch⟩, ⟨flagsOfDataSayWhatIsMeant.watch⟩,
    ⟨flagsOfDataAreUnderstood.watch⟩, ⟨reportEnumerationsHaveTheirValues.watch⟩, ⟨reportValuesSayWhatIsMeant.watch⟩, ⟨reportValuesAreUnderstood.watch⟩, ⟨decisionEnumerationsHaveTheirValues.watch⟩,
    ⟨decisionValuesSayWhatIsMeant.watch⟩, ⟨decisionValuesAreUnderstood.watch⟩, ⟨policySimpleTypesHaveTheirForm.watch⟩, ⟨removableDirectionMayBeNull.watch⟩]
  scenario := courseOfPolicyValue 1 flagsOfReportsSayWhatIsMeant.respected ++ courseOfPolicyConclusion 2 flagsOfReportsAreUnderstood.respected ++ courseOfPolicyValue 3 flagsOfRulesSayWhatIsMeant.respected ++
    courseOfPolicyConclusion 4 flagsOfRulesAreUnderstood.respected ++ courseOfPolicyValue 5 flagsOfDataSayWhatIsMeant.respected ++ courseOfPolicyConclusion 6 flagsOfDataAreUnderstood.respected ++
    courseOfPolicyValue 7 reportEnumerationsHaveTheirValues.respected ++ courseOfPolicyValue 8 reportValuesSayWhatIsMeant.respected ++ courseOfPolicyConclusion 9 reportValuesAreUnderstood.respected ++
    courseOfPolicyValue 10 decisionEnumerationsHaveTheirValues.respected ++ courseOfPolicyValue 11 decisionValuesSayWhatIsMeant.respected ++
    courseOfPolicyConclusion 12 decisionValuesAreUnderstood.respected ++ courseOfPolicyValue 13 policySimpleTypesHaveTheirForm.respected ++ courseOfPolicyValue 14 removableDirectionMayBeNull.respected
  together := Or.inr (by decide +kernel)

def policySharedSubject : Subject where
  title := "5G session policies: what data types share"
  members := [⟨mapsAreKeyedByIdentity.watch⟩, ⟨encodingsFollowTheirSource.watch⟩, ⟨burstVolumeHasItsAttribute.watch⟩, ⟨burstAttributesKeepToTheirRange.watch⟩, ⟨tosTrafficClassHasItsLayout.watch⟩,
    ⟨onlineAndOfflineDiffer.watch⟩, ⟨interworkingValuesStayThere.watch⟩, ⟨policySimpleTypesAreSupported.watch⟩, ⟨pcfWaitsForTheGateway.watch⟩]
  scenario := courseOfPolicyValue 1 mapsAreKeyedByIdentity.respected ++ courseOfPolicyDeed 2 encodingsFollowTheirSource.respected ++ courseOfPolicyValue 3 burstVolumeHasItsAttribute.respected ++
    courseOfPolicyValue 4 burstAttributesKeepToTheirRange.respected ++ courseOfPolicyValue 5 tosTrafficClassHasItsLayout.respected ++ courseOfPolicyValue 6 onlineAndOfflineDiffer.respected ++
    courseOfPolicyValue 7 interworkingValuesStayThere.respected ++ courseOfPolicyDeed 8 policySimpleTypesAreSupported.respected ++ courseOfPolicyDeed 9 pcfWaitsForTheGateway.respected
  together := Or.inr (by decide +kernel)

def policyRequestDataSubject : Subject where
  title := "5G session policies: what the SMF gives"
  members := [⟨gpsiIsExternalIdOrMsisdn.watch⟩, ⟨domainsAndDnnsStayDistinct.watch⟩, ⟨smfMayChooseTheseValues.watch⟩, ⟨pcfUsesTheDnnAsReceived.watch⟩, ⟨bothLocationsMayBeGiven.watch⟩,
    ⟨locationTimeIsOf3gppAccess.watch⟩, ⟨traceRequestFitsTheChange.watch⟩, ⟨reportedAreasHaveTheirState.watch⟩, ⟨failureReportIsNotForACreation.watch⟩, ⟨sessionChargingIdNeedsNoEps.watch⟩,
    ⟨furtherPrefixesMayBeReported.watch⟩, ⟨bridgeIdMayBeAnyIdentity.watch⟩]
  scenario := courseOfPolicyValue 1 gpsiIsExternalIdOrMsisdn.respected ++ courseOfPolicyDeed 2 domainsAndDnnsStayDistinct.respected ++ courseOfPolicyDeed 3 smfMayChooseTheseValues.respected ++
    courseOfPolicyDeed 4 pcfUsesTheDnnAsReceived.respected ++ courseOfPolicyValue 5 bothLocationsMayBeGiven.respected ++ courseOfPolicyValue 6 locationTimeIsOf3gppAccess.respected ++
    courseOfPolicyValue 7 traceRequestFitsTheChange.respected ++ courseOfPolicyValue 8 reportedAreasHaveTheirState.respected ++ courseOfPolicyValue 9 failureReportIsNotForACreation.respected ++
    courseOfPolicyValue 10 sessionChargingIdNeedsNoEps.respected ++ courseOfPolicyValue 11 furtherPrefixesMayBeReported.respected ++ courseOfPolicyValue 12 bridgeIdMayBeAnyIdentity.respected
  together := Or.inr (by decide +kernel)

def policyReportDataSubject : Subject where
  title := "5G session policies: what the SMF reports"
  members := [⟨detectedFlowsHaveTheirDescription.watch⟩, ⟨versionsAreOfTheRulesReported.watch⟩, ⟨missingAlternativeIsUnderstood.watch⟩, ⟨missingSupportMayBeReported.watch⟩, ⟨missingSupportIsForMissedTargets.watch⟩,
    ⟨directionOfMissedTargetsMayBeGiven.watch⟩, ⟨delayReportsHaveOneElement.watch⟩, ⟨errorReportsGiveTheirCause.watch⟩, ⟨requestedDataAreReportedAtTheEnd.watch⟩, ⟨gatewayFailureIsNotForRemovals.watch⟩,
    ⟨failedSessionChangesHaveTheirCode.watch⟩]
  scenario := courseOfPolicyValue 1 detectedFlowsHaveTheirDescription.respected ++ courseOfPolicyValue 2 versionsAreOfTheRulesReported.respected ++
    courseOfPolicyConclusion 3 missingAlternativeIsUnderstood.respected ++ courseOfPolicyValue 4 missingSupportMayBeReported.respected ++
    courseOfPolicyValue 5 missingSupportIsForMissedTargets.respected ++ courseOfPolicyValue 6 directionOfMissedTargetsMayBeGiven.respected ++ courseOfPolicyValue 7 delayReportsHaveOneElement.respected ++
    courseOfPolicyValue 8 errorReportsGiveTheirCause.respected ++ courseOfPolicyDeed 9 requestedDataAreReportedAtTheEnd.respected ++ courseOfPolicyValue 10 gatewayFailureIsNotForRemovals.respected ++
    courseOfPolicyValue 11 failedSessionChangesHaveTheirCode.respected
  together := Or.inr (by decide +kernel)

def policyDecisionSubject : Subject where
  title := "5G session policies: decisions of the PCF"
  members := [⟨provisionedAttributesStay.watch⟩, ⟨bothIpIndexesMayBeGiven.watch⟩, ⟨recoveryStatusAsksToRestore.watch⟩, ⟨offloadingIsForTheServingNetwork.watch⟩, ⟨firstChargingHasAMethod.watch⟩,
    ⟨provisionedAreasHaveNoState.watch⟩, ⟨containerAndFailureReportExcludeEachOther.watch⟩, ⟨smfChargesAsDecided.watch⟩, ⟨smfKeepsFromTheseCharges.watch⟩, ⟨smfMayChooseTheChf.watch⟩,
    ⟨smfActsOnTheDecision.watch⟩, ⟨pcfKeepsDecisionsConsistent.watch⟩, ⟨smfMayIdentifyByEitherPart.watch⟩, ⟨conditionsAreObserved.watch⟩, ⟨conditionedDecisionsWait.watch⟩]
  scenario := courseOfPolicyValue 1 provisionedAttributesStay.respected ++ courseOfPolicyValue 2 bothIpIndexesMayBeGiven.respected ++ courseOfPolicyValue 3 recoveryStatusAsksToRestore.respected ++
    courseOfPolicyValue 4 offloadingIsForTheServingNetwork.respected ++ courseOfPolicyValue 5 firstChargingHasAMethod.respected ++ courseOfPolicyValue 6 provisionedAreasHaveNoState.respected ++
    courseOfPolicyMessage 7 containerAndFailureReportExcludeEachOther.respected ++ courseOfPolicyDeed 8 smfChargesAsDecided.respected ++ courseOfPolicyDeed 9 smfKeepsFromTheseCharges.respected ++
    courseOfPolicyDeed 10 smfMayChooseTheChf.respected ++ courseOfPolicyDeed 11 smfActsOnTheDecision.respected ++ courseOfPolicyDeed 12 pcfKeepsDecisionsConsistent.respected ++
    courseOfPolicyDeed 13 smfMayIdentifyByEitherPart.respected ++ courseOfPolicyDeed 14 conditionsAreObserved.respected ++ courseOfPolicyDeed 15 conditionedDecisionsWait.respected
  together := Or.inr (by decide +kernel)

def pccRuleSubject : Subject where
  title := "5G session policies: PCC rules"
  members := [⟨precedenceIsInItsRange.watch⟩, ⟨burstWindowShutsOutAdaptation.watch⟩, ⟨oneMonitoringDecisionWithoutEnQoSMon.watch⟩, ⟨consumerFeaturesAreKeyedByService.watch⟩, ⟨smfAppliesThePccRule.watch⟩,
    ⟨pcfKeepsPccRulesConsistent.watch⟩, ⟨rediscoveryIsAppliedOnce.watch⟩, ⟨equalKeysMayShare.watch⟩, ⟨ethernetFilterIsDownlink.watch⟩, ⟨macRangesNeedTheirFeature.watch⟩, ⟨directionStaysSpecified.watch⟩,
    ⟨unspecifiedFilterIsBidirectional.watch⟩]
  scenario := courseOfPolicyValue 1 precedenceIsInItsRange.respected ++ courseOfPolicyValue 2 burstWindowShutsOutAdaptation.respected ++ courseOfPolicyValue 3 oneMonitoringDecisionWithoutEnQoSMon.respected ++
    courseOfPolicyValue 4 consumerFeaturesAreKeyedByService.respected ++ courseOfPolicyDeed 5 smfAppliesThePccRule.respected ++ courseOfPolicyDeed 6 pcfKeepsPccRulesConsistent.respected ++
    courseOfPolicyDeed 7 rediscoveryIsAppliedOnce.respected ++ courseOfPolicyDeed 8 equalKeysMayShare.respected ++ courseOfPolicyValue 9 ethernetFilterIsDownlink.respected ++
    courseOfPolicyValue 10 macRangesNeedTheirFeature.respected ++ courseOfPolicyValue 11 directionStaysSpecified.respected ++ courseOfPolicyDeed 12 unspecifiedFilterIsBidirectional.respected
  together := Or.inr (by decide +kernel)

def policyDecisionDataSubject : Subject where
  title := "5G session policies: decision data"
  members := [⟨alternativeQosKeepsToItsAttributes.watch⟩, ⟨alternativeBurstNeedsRelease19.watch⟩, ⟨alternativeBurstMayBeGiven.watch⟩, ⟨flowStatusIsNotRemoved.watch⟩, ⟨steeringAndRoutingMayBeTogether.watch⟩,
    ⟨smfControlsTheTraffic.watch⟩, ⟨smfShouldFollowTheIndications.watch⟩, ⟨latencyMayDecideTheRelocation.watch⟩, ⟨successfulConnectivityIsNotNotified.watch⟩, ⟨usageIsMeasuredAsDecided.watch⟩,
    ⟨firstRedirectionIsEnabled.watch⟩, ⟨absentRedirectionFlagKeepsItsValue.watch⟩, ⟨redirectAddressFitsItsKind.watch⟩, ⟨pathChangesMayGoToThePcf.watch⟩, ⟨loadIsInTens.watch⟩,
    ⟨redundancyHasOneThreshold.watch⟩, ⟨redundancyShutsOutLowLayer.watch⟩, ⟨notificationTargetIsNotTakenAway.watch⟩, ⟨measuredParametersAreOfTheirKind.watch⟩, ⟨congestionIsReportedOnEvents.watch⟩,
    ⟨thresholdsMayBeTheBitRatesAskedFor.watch⟩, ⟨givenPeriodsAreNotMeasured.watch⟩, ⟨periodsMayBeMeasured.watch⟩]
  scenario := courseOfPolicyValue 1 alternativeQosKeepsToItsAttributes.respected ++ courseOfPolicyValue 2 alternativeBurstNeedsRelease19.respected ++ courseOfPolicyValue 3 alternativeBurstMayBeGiven.respected ++
    courseOfPolicyValue 4 flowStatusIsNotRemoved.respected ++ courseOfPolicyValue 5 steeringAndRoutingMayBeTogether.respected ++ courseOfPolicyDeed 6 smfControlsTheTraffic.respected ++
    courseOfPolicyDeed 7 smfShouldFollowTheIndications.respected ++ courseOfPolicyDeed 8 latencyMayDecideTheRelocation.respected ++ courseOfPolicyDeed 9 successfulConnectivityIsNotNotified.respected ++
    courseOfPolicyDeed 10 usageIsMeasuredAsDecided.respected ++ courseOfPolicyValue 11 firstRedirectionIsEnabled.respected ++ courseOfPolicyDeed 12 absentRedirectionFlagKeepsItsValue.respected ++
    courseOfPolicyValue 13 redirectAddressFitsItsKind.respected ++ courseOfPolicyValue 14 pathChangesMayGoToThePcf.respected ++ courseOfPolicyValue 15 loadIsInTens.respected ++
    courseOfPolicyValue 16 redundancyHasOneThreshold.respected ++ courseOfPolicyValue 17 redundancyShutsOutLowLayer.respected ++ courseOfPolicyValue 18 notificationTargetIsNotTakenAway.respected ++
    courseOfPolicyValue 19 measuredParametersAreOfTheirKind.respected ++ courseOfPolicyValue 20 congestionIsReportedOnEvents.respected ++
    courseOfPolicyValue 21 thresholdsMayBeTheBitRatesAskedFor.respected ++ courseOfPolicyValue 22 givenPeriodsAreNotMeasured.respected ++ courseOfPolicyValue 23 periodsMayBeMeasured.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
