import FiveG.Smf.Meanings
import FiveG.Smf.Objects
import FiveG.Smf.ObjectNotes

/-! The subjects of the rules on the data types of the PDU session service of the SMF. Each subject has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfMessage courseOfAmfDeed)

def flagMeaningsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: meaning of the flags"
  members := [⟨flagsOfSmRequestsAreWrittenWithTheirMeaning.watch⟩, ⟨flagsOfSmRequestsAreReadWithTheirMeaning.watch⟩, ⟨flagsOnSessionActionsAreWrittenWithTheirMeaning.watch⟩,
    ⟨flagsOnSessionActionsAreReadWithTheirMeaning.watch⟩, ⟨flagsOfSessionGrantsAreWrittenWithTheirMeaning.watch⟩, ⟨flagsOfSessionGrantsAreReadWithTheirMeaning.watch⟩,
    ⟨flagsThatAreOnlyTrueAreWrittenWithTheirMeaning.watch⟩, ⟨flagsThatAreOnlyTrueAreReadWithTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 flagsOfSmRequestsAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 flagsOfSmRequestsAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 3 flagsOnSessionActionsAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 4 flagsOnSessionActionsAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 5 flagsOfSessionGrantsAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 6 flagsOfSessionGrantsAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 7 flagsThatAreOnlyTrueAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 8 flagsThatAreOnlyTrueAreReadWithTheirMeaning.respected
  together := Or.inr (by decide +kernel)

def enumerationMeaningsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: enumerations"
  members := [⟨valuesOfSessionStatesAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfSessionStatesAreReadWithTheirMeaning.watch⟩, ⟨valuesOfSessionStatesAreInTheirTable.watch⟩,
    ⟨causesOfSessionEventsAreWrittenWithTheirMeaning.watch⟩, ⟨causesOfSessionEventsAreReadWithTheirMeaning.watch⟩, ⟨causesOfSessionEventsAreInTheirTable.watch⟩,
    ⟨valuesOnSmInformationAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOnSmInformationAreReadWithTheirMeaning.watch⟩, ⟨valuesOnSmInformationAreInTheirTable.watch⟩,
    ⟨valuesOfUserPlaneMonitoringAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfUserPlaneMonitoringAreReadWithTheirMeaning.watch⟩, ⟨valuesOfUserPlaneMonitoringAreInTheirTable.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 valuesOfSessionStatesAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 valuesOfSessionStatesAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 3 valuesOfSessionStatesAreInTheirTable.respected ++ SmPolicy.courseOfPolicyValue 4 causesOfSessionEventsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 5 causesOfSessionEventsAreReadWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyValue 6 causesOfSessionEventsAreInTheirTable.respected ++
    SmPolicy.courseOfPolicyValue 7 valuesOnSmInformationAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 8 valuesOnSmInformationAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 9 valuesOnSmInformationAreInTheirTable.respected ++ SmPolicy.courseOfPolicyValue 10 valuesOfUserPlaneMonitoringAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 11 valuesOfUserPlaneMonitoringAreReadWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyValue 12 valuesOfUserPlaneMonitoringAreInTheirTable.respected
  together := Or.inr (by decide +kernel)

def otherValuesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: simple types and absent attributes"
  members := [⟨absencesInSmMessagesAreWrittenWithTheirMeaning.watch⟩, ⟨absencesInSmMessagesAreReadWithTheirMeaning.watch⟩, ⟨silenceSaysNothingOnSupport.watch⟩,
    ⟨sessionSimpleTypesHaveTheirForm.watch⟩, ⟨sessionElementsAreThoseOfTheirType.watch⟩, ⟨tunnelIdentifierWritesItsNumber.watch⟩, ⟨bearerStatusTellsTheActiveBearers.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 absencesInSmMessagesAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 absencesInSmMessagesAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 3 silenceSaysNothingOnSupport.respected ++ SmPolicy.courseOfPolicyValue 4 sessionSimpleTypesHaveTheirForm.respected ++
    SmPolicy.courseOfPolicyValue 5 sessionElementsAreThoseOfTheirType.respected ++ SmPolicy.courseOfPolicyValue 6 tunnelIdentifierWritesItsNumber.respected ++
    SmPolicy.courseOfPolicyValue 7 bearerStatusTellsTheActiveBearers.respected
  together := Or.inr (by decide +kernel)

def contextMessagesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: types of the messages on SM contexts"
  members := [⟨objectsOfSmContextMessagesHaveTheirAttributes.watch⟩, ⟨neededAttributesOfSmContextMessagesAreGiven.watch⟩, ⟨attributesOfSmContextMessagesStayInTheirCase.watch⟩,
    ⟨attributesOfSmContextMessagesMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfSmContextMessagesMayBeGiven.watch⟩, ⟨recommendedAttributesOfSmContextMessagesAreGiven.watch⟩,
    ⟨attributesOfSmContextMessagesSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfSmContextMessagesHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfSmContextMessagesAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfSmContextMessagesStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfSmContextMessagesMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfSmContextMessagesMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfSmContextMessagesAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfSmContextMessagesSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def anchorMessagesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: types of the messages on PDU sessions"
  members := [⟨objectsOfAnchorMessagesHaveTheirAttributes.watch⟩, ⟨neededAttributesOfAnchorMessagesAreGiven.watch⟩, ⟨attributesOfAnchorMessagesStayInTheirCase.watch⟩,
    ⟨attributesOfAnchorMessagesMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfAnchorMessagesMayBeGiven.watch⟩, ⟨recommendedAttributesOfAnchorMessagesAreGiven.watch⟩,
    ⟨attributesOfAnchorMessagesSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfAnchorMessagesHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfAnchorMessagesAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfAnchorMessagesStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfAnchorMessagesMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfAnchorMessagesMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfAnchorMessagesAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfAnchorMessagesSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def flowItemsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: types for QoS flows"
  members := [⟨objectsOfFlowItemsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfFlowItemsAreGiven.watch⟩, ⟨attributesOfFlowItemsStayInTheirCase.watch⟩,
    ⟨attributesOfFlowItemsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfFlowItemsMayBeGiven.watch⟩, ⟨recommendedAttributesOfFlowItemsAreGiven.watch⟩, ⟨attributesOfFlowItemsSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfFlowItemsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfFlowItemsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfFlowItemsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfFlowItemsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfFlowItemsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfFlowItemsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfFlowItemsSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def transferredContextsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: types of a transferred SM context"
  members := [⟨objectsOfTransferredContextsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfTransferredContextsAreGiven.watch⟩, ⟨attributesOfTransferredContextsStayInTheirCase.watch⟩,
    ⟨attributesOfTransferredContextsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfTransferredContextsMayBeGiven.watch⟩, ⟨recommendedAttributesOfTransferredContextsAreGiven.watch⟩,
    ⟨attributesOfTransferredContextsSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfTransferredContextsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfTransferredContextsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfTransferredContextsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfTransferredContextsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfTransferredContextsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfTransferredContextsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfTransferredContextsSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def neededFlagsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: flags that are true when they are called for"
  members := [⟨neededFlagsSayTrue.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 neededFlagsSayTrue.respected
  together := Or.inr (by decide +kernel)

def bondsAndCasesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: bonds between attributes and values due in a case"
  members := [⟨attributesOfSessionObjectsKeepTheirBonds.watch⟩, ⟨sessionValuesDueInACaseAreGiven.watch⟩, ⟨undeliveredPrioritiesShouldBeTold.watch⟩,
    ⟨secondaryRatUsageIsReportedInTheNewAttribute.watch⟩, ⟨protectionIsNotWantedWithoutItsRate.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 attributesOfSessionObjectsKeepTheirBonds.respected ++ SmPolicy.courseOfPolicyValue 2 sessionValuesDueInACaseAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 undeliveredPrioritiesShouldBeTold.respected ++ SmPolicy.courseOfPolicyValue 4 secondaryRatUsageIsReportedInTheNewAttribute.respected ++
    SmPolicy.courseOfPolicyValue 5 protectionIsNotWantedWithoutItsRate.respected
  together := Or.inr (by decide +kernel)

def flowNotesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: notes on QoS flows"
  members := [⟨transferredFlowsHaveEmptyRules.watch⟩, ⟨flowWithTheDefaultRuleIsAmongTheFlows.watch⟩, ⟨flowsOfAnInsertionMayHaveOldRules.watch⟩, ⟨monitoringStopsWithNone.watch⟩,
    ⟨onlyChangedPartsOfAProfileAreGiven.watch⟩, ⟨onlyChangedBearersAreUpdated.watch⟩, ⟨updatedBearersAreComplete.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 transferredFlowsHaveEmptyRules.respected ++ SmPolicy.courseOfPolicyValue 2 flowWithTheDefaultRuleIsAmongTheFlows.respected ++
    SmPolicy.courseOfPolicyValue 3 flowsOfAnInsertionMayHaveOldRules.respected ++ SmPolicy.courseOfPolicyValue 4 monitoringStopsWithNone.respected ++
    SmPolicy.courseOfPolicyValue 5 onlyChangedPartsOfAProfileAreGiven.respected ++ SmPolicy.courseOfPolicyValue 6 onlyChangedBearersAreUpdated.respected ++
    SmPolicy.courseOfPolicyValue 7 updatedBearersAreComplete.respected
  together := Or.inr (by decide +kernel)

def chargingIdentifiersInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: charging identifiers"
  members := [⟨chargingIdentifierIsA32BitNumber.watch⟩, ⟨bothChargingIdentifiersHaveTheSameBase.watch⟩, ⟨unsureSmfGivesBothChargingIdentifiers.watch⟩, ⟨homeProvidedIdentifiersGoOn.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 chargingIdentifierIsA32BitNumber.respected ++ SmPolicy.courseOfPolicyValue 2 bothChargingIdentifiersHaveTheSameBase.respected ++
    SmPolicy.courseOfPolicyValue 3 unsureSmfGivesBothChargingIdentifiers.respected ++ SmPolicy.courseOfPolicyValue 4 homeProvidedIdentifiersGoOn.respected
  together := Or.inr (by decide +kernel)

def listsAndMapsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: lists and maps"
  members := [⟨listsOfAnchorsAreInTheSameOrder.watch⟩, ⟨sessionMapsHaveTheirKeys.watch⟩, ⟨decisionsForAnIsmfStayWithinTheirList.watch⟩, ⟨decisionsMayHaveTheseAttributes.watch⟩,
    ⟨decisionsHaveTheirIdentity.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 listsOfAnchorsAreInTheSameOrder.respected ++ SmPolicy.courseOfPolicyValue 2 sessionMapsHaveTheirKeys.respected ++
    SmPolicy.courseOfPolicyValue 3 decisionsForAnIsmfStayWithinTheirList.respected ++ SmPolicy.courseOfPolicyValue 4 decisionsMayHaveTheseAttributes.respected ++
    SmPolicy.courseOfPolicyValue 5 decisionsHaveTheirIdentity.respected
  together := Or.inr (by decide +kernel)

def offloadingPoliciesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: offloading policies"
  members := [⟨knownPoliciesAreGivenByTheirIdentifier.watch⟩, ⟨offloadingPoliciesAreComplete.watch⟩, ⟨allPoliciesMayBeRemoved.watch⟩, ⟨policyIsNotInBothLists.watch⟩, ⟨bothListsMayBeThere.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 knownPoliciesAreGivenByTheirIdentifier.respected ++ SmPolicy.courseOfPolicyValue 2 offloadingPoliciesAreComplete.respected ++
    SmPolicy.courseOfPolicyValue 3 allPoliciesMayBeRemoved.respected ++ SmPolicy.courseOfPolicyValue 4 policyIsNotInBothLists.respected ++ SmPolicy.courseOfPolicyValue 5 bothListsMayBeThere.respected
  together := Or.inr (by decide +kernel)

def networkNamesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: names of data networks, networks and URIs"
  members := [⟨dnnForTheHomeNetworkIsFull.watch⟩, ⟨dnnWithinANetworkShouldBeFull.watch⟩, ⟨dnnWithoutOperatorIsOfTheServingNetwork.watch⟩, ⟨dnnNamesTheTargetNetwork.watch⟩,
    ⟨dnnGoesOnToTheAnchor.watch⟩, ⟨sharedNetworkTellsTheSelectedOperator.watch⟩, ⟨sharedNetworkTellsBothPlmnsWithinIt.watch⟩, ⟨networksOfAnSnpnHaveTheirNid.watch⟩, ⟨referencesAreAbsoluteUris.watch⟩,
    ⟨apiUrisHaveTheirForm.watch⟩, ⟨urisOfTheNrfAreThoseOfItsServices.watch⟩, ⟨sliceIsTheReplacedOneAtTheEnd.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 dnnForTheHomeNetworkIsFull.respected ++ SmPolicy.courseOfPolicyValue 2 dnnWithinANetworkShouldBeFull.respected ++
    SmPolicy.courseOfPolicyConclusion 3 dnnWithoutOperatorIsOfTheServingNetwork.respected ++ SmPolicy.courseOfPolicyValue 4 dnnNamesTheTargetNetwork.respected ++
    SmPolicy.courseOfPolicyValue 5 dnnGoesOnToTheAnchor.respected ++ SmPolicy.courseOfPolicyValue 6 sharedNetworkTellsTheSelectedOperator.respected ++
    SmPolicy.courseOfPolicyValue 7 sharedNetworkTellsBothPlmnsWithinIt.respected ++ SmPolicy.courseOfPolicyValue 8 networksOfAnSnpnHaveTheirNid.respected ++
    SmPolicy.courseOfPolicyValue 9 referencesAreAbsoluteUris.respected ++ SmPolicy.courseOfPolicyValue 10 apiUrisHaveTheirForm.respected ++
    SmPolicy.courseOfPolicyValue 11 urisOfTheNrfAreThoseOfItsServices.respected ++ SmPolicy.courseOfPolicyValue 12 sliceIsTheReplacedOneAtTheEnd.respected
  together := Or.inr (by decide +kernel)

def conclusionsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: what a receiver concludes"
  members := [⟨silenceMeansThisInItsCase.watch⟩, ⟨silenceOnEpsMeansNone.watch⟩, ⟨selectionModeIsAboutTheSelectedDnn.watch⟩, ⟨tunnelIdentifierIsForBothAddresses.watch⟩,
    ⟨silentBurstVolumeIsThatOfTheProfile.watch⟩, ⟨lowerIndexIsPreferred.watch⟩, ⟨reflectiveQosIsIgnoredForGbr.watch⟩, ⟨uplinkRateCountsForBothDirections.watch⟩]
  scenario := SmPolicy.courseOfPolicyConclusion 1 silenceMeansThisInItsCase.respected ++ SmPolicy.courseOfPolicyConclusion 2 silenceOnEpsMeansNone.respected ++
    SmPolicy.courseOfPolicyConclusion 3 selectionModeIsAboutTheSelectedDnn.respected ++ SmPolicy.courseOfPolicyConclusion 4 tunnelIdentifierIsForBothAddresses.respected ++
    SmPolicy.courseOfPolicyConclusion 5 silentBurstVolumeIsThatOfTheProfile.respected ++ SmPolicy.courseOfPolicyConclusion 6 lowerIndexIsPreferred.respected ++
    SmPolicy.courseOfPolicyConclusion 7 reflectiveQosIsIgnoredForGbr.respected ++ SmPolicy.courseOfPolicyConclusion 8 uplinkRateCountsForBothDirections.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
