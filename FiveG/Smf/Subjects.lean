import FiveG.Smf.Api
import FiveG.Smf.Errors
import FiveG.Smf.Transport
import FiveG.Smf.Features
import FiveG.Smf.Duties

/-! The subjects of the rules on the PDU session service of the SMF as a service: its operations, errors, transport and features, and what the nodes do with what they receive. Each subject has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfMessage courseOfAmfDeed)

def operationsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: operations, methods and URIs"
  members := [⟨sessionOperationsServeTheirPurpose.watch⟩, ⟨sessionOperationsHaveTheirMethodAndUri.watch⟩, ⟨sessionResourcesHaveOnlyTheirOperations.watch⟩, ⟨sessionApiHasItsVersion.watch⟩,
    ⟨someSessionRequestsHaveNoQuery.watch⟩, ⟨sessionResourceIsAddressedByItsReference.watch⟩, ⟨sessionResourcesFollowTheirArchetype.watch⟩]
  scenario := courseOfAmfMessage 1 sessionOperationsServeTheirPurpose.respected ++ courseOfAmfMessage 2 sessionOperationsHaveTheirMethodAndUri.respected ++
    courseOfAmfMessage 3 sessionResourcesHaveOnlyTheirOperations.respected ++ courseOfAmfMessage 4 sessionApiHasItsVersion.respected ++
    courseOfAmfMessage 5 someSessionRequestsHaveNoQuery.respected ++ courseOfAmfMessage 6 sessionResourceIsAddressedByItsReference.respected ++
    courseOfAmfDeed 7 sessionResourcesFollowTheirArchetype.respected
  together := Or.inr (by decide +kernel)

def bodiesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: bodies"
  members := [⟨sessionMessagesHaveTheirBody.watch⟩, ⟨optionalSessionBodyHasItsType.watch⟩, ⟨fetchMayGoWithoutParameters.watch⟩, ⟨fetchMayHaveParameters.watch⟩, ⟨answers204HaveNoBody.watch⟩]
  scenario := courseOfAmfMessage 1 sessionMessagesHaveTheirBody.respected ++ courseOfAmfMessage 2 optionalSessionBodyHasItsType.respected ++
    courseOfAmfMessage 3 fetchMayGoWithoutParameters.respected ++ courseOfAmfMessage 4 fetchMayHaveParameters.respected ++ courseOfAmfMessage 5 answers204HaveNoBody.respected
  together := Or.inr (by decide +kernel)

def successesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: success codes and Location"
  members := [⟨sessionSuccessHasItsCode.watch⟩, ⟨updateAnswerHasABodyWhenNeeded.watch⟩, ⟨releaseReturnsNothingWithoutItsFeature.watch⟩, ⟨createdSessionResourceIsAtItsUri.watch⟩]
  scenario := courseOfAmfMessage 1 sessionSuccessHasItsCode.respected ++ courseOfAmfMessage 2 updateAnswerHasABodyWhenNeeded.respected ++
    courseOfAmfMessage 3 releaseReturnsNothingWithoutItsFeature.respected ++ courseOfAmfMessage 4 createdSessionResourceIsAtItsUri.respected
  together := Or.inr (by decide +kernel)

def redirectionsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: redirections"
  members := [⟨sessionRequestsMayBeRedirected.watch⟩, ⟨sessionRedirectionGivesAnotherUri.watch⟩, ⟨sessionRedirectionStaysInTheSet.watch⟩, ⟨newSessionTargetMayBeNamed.watch⟩,
    ⟨newSessionTargetIsTrue.watch⟩, ⟨otherSmfOfTheSetIsNamed.watch⟩, ⟨sessionRedirectionMayHaveABody.watch⟩, ⟨bodyOfASessionRedirectionHasItsType.watch⟩, ⟨scpNamesTheReselectedSmf.watch⟩]
  scenario := courseOfAmfMessage 1 sessionRequestsMayBeRedirected.respected ++ courseOfAmfMessage 2 sessionRedirectionGivesAnotherUri.respected ++
    courseOfAmfMessage 3 sessionRedirectionStaysInTheSet.respected ++ courseOfAmfMessage 4 newSessionTargetMayBeNamed.respected ++ courseOfAmfMessage 5 newSessionTargetIsTrue.respected ++
    courseOfAmfMessage 6 otherSmfOfTheSetIsNamed.respected ++ courseOfAmfMessage 7 sessionRedirectionMayHaveABody.respected ++ courseOfAmfMessage 8 bodyOfASessionRedirectionHasItsType.respected ++
    courseOfAmfDeed 9 scpNamesTheReselectedSmf.respected
  together := Or.inr (by decide +kernel)

def statusCodesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: status codes of errors"
  members := [⟨sessionFailureHasAListedCode.watch⟩, ⟨mandatorySessionErrorCodesApply.watch⟩]
  scenario := courseOfAmfMessage 1 sessionFailureHasAListedCode.respected ++ courseOfAmfDeed 2 mandatorySessionErrorCodesApply.respected
  together := Or.inr (by decide +kernel)

def applicationErrorsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: application errors"
  members := [⟨sessionReasonHasItsCodeAndCause.watch⟩, ⟨someSessionReasonsHaveTheirCode.watch⟩, ⟨someSessionReasonsMayHaveTheirCause.watch⟩, ⟨sessionErrorMeansWhatItSays.watch⟩,
    ⟨sessionCauseIsOneOfItsRow.watch⟩, ⟨commonErrorsMayBeUsedHere.watch⟩, ⟨smfWithoutResourcesIsAvoided.watch⟩, ⟨rateRefusalMayCountInIndicators.watch⟩]
  scenario := courseOfAmfMessage 1 sessionReasonHasItsCodeAndCause.respected ++ courseOfAmfMessage 2 someSessionReasonsHaveTheirCode.respected ++
    courseOfAmfMessage 3 someSessionReasonsMayHaveTheirCause.respected ++ courseOfAmfMessage 4 sessionErrorMeansWhatItSays.respected ++ courseOfAmfMessage 5 sessionCauseIsOneOfItsRow.respected ++
    courseOfAmfMessage 6 commonErrorsMayBeUsedHere.respected ++ courseOfAmfDeed 7 smfWithoutResourcesIsAvoided.respected ++ courseOfAmfDeed 8 rateRefusalMayCountInIndicators.respected
  together := Or.inr (by decide +kernel)

def errorBodiesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: bodies of errors"
  members := [⟨sessionErrorsOfAnSmfHaveTheirType.watch⟩, ⟨sessionErrorWithoutContentIsOutsideTheLogic.watch⟩, ⟨sessionErrorsOutsideTheLogicMayBeEmpty.watch⟩, ⟨proxiesMaySendProblemDetails.watch⟩,
    ⟨badGatewayWithSmInformationNeedsTheFeature.watch⟩, ⟨badGatewayWithoutTheFeatureHasProblemDetails.watch⟩, ⟨badGatewayMayReturnSmInformation.watch⟩, ⟨otherSessionErrorsHaveTheirType.watch⟩,
    ⟨refusedFetchHasDetails.watch⟩, ⟨undeliveredDataHaveTheirError.watch⟩, ⟨undeliveredDataTellTheWait.watch⟩]
  scenario := courseOfAmfMessage 1 sessionErrorsOfAnSmfHaveTheirType.respected ++ courseOfAmfMessage 2 sessionErrorWithoutContentIsOutsideTheLogic.respected ++
    courseOfAmfMessage 3 sessionErrorsOutsideTheLogicMayBeEmpty.respected ++ courseOfAmfMessage 4 proxiesMaySendProblemDetails.respected ++
    courseOfAmfMessage 5 badGatewayWithSmInformationNeedsTheFeature.respected ++ courseOfAmfMessage 6 badGatewayWithoutTheFeatureHasProblemDetails.respected ++
    courseOfAmfMessage 7 badGatewayMayReturnSmInformation.respected ++ courseOfAmfMessage 8 otherSessionErrorsHaveTheirType.respected ++ courseOfAmfMessage 9 refusedFetchHasDetails.respected ++
    courseOfAmfMessage 10 undeliveredDataHaveTheirError.respected ++ courseOfAmfMessage 11 undeliveredDataTellTheWait.respected
  together := Or.inr (by decide +kernel)

def errorOriginsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: where an error comes from"
  members := [⟨errorFromTheAnchorIsToldAsRemote.watch⟩, ⟨errorOfAVisitedSmfMayBeToldAsLocal.watch⟩, ⟨unreachablePeerIsTold.watch⟩]
  scenario := courseOfAmfMessage 1 errorFromTheAnchorIsToldAsRemote.respected ++ courseOfAmfMessage 2 errorOfAVisitedSmfMayBeToldAsLocal.respected ++
    courseOfAmfMessage 3 unreachablePeerIsTold.respected
  together := Or.inr (by decide +kernel)

def mediaTypesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: media types and multipart messages"
  members := [⟨sessionBodiesHaveTheirMediaType.watch⟩, ⟨sessionMultipartIsWellFormed.watch⟩, ⟨sessionBinaryDataComeInTheirPart.watch⟩, ⟨sessionRootNeedsNoStart.watch⟩,
    ⟨multipartHasThePayloadsOfItsInterface.watch⟩, ⟨sessionBinaryPartsHaveTheirSubtype.watch⟩, ⟨sessionContentTypesAreSupported.watch⟩, ⟨sessionMultipartIsSupportedWhereNeeded.watch⟩]
  scenario := courseOfAmfMessage 1 sessionBodiesHaveTheirMediaType.respected ++ courseOfAmfMessage 2 sessionMultipartIsWellFormed.respected ++
    courseOfAmfMessage 3 sessionBinaryDataComeInTheirPart.respected ++ courseOfAmfMessage 4 sessionRootNeedsNoStart.respected ++
    courseOfAmfMessage 5 multipartHasThePayloadsOfItsInterface.respected ++ courseOfAmfMessage 6 sessionBinaryPartsHaveTheirSubtype.respected ++
    courseOfAmfDeed 7 sessionContentTypesAreSupported.respected ++ courseOfAmfDeed 8 sessionMultipartIsSupportedWhereNeeded.respected
  together := Or.inr (by decide +kernel)

def binaryContentsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: what the binary data encode"
  members := [⟨sessionBinaryDataEncodeWhatTheyAre.watch⟩, ⟨n4MessageHasNoTransportHeader.watch⟩, ⟨n1SmMessagesMayBeThese.watch⟩, ⟨n2SmInformationMayBeThese.watch⟩,
    ⟨n1InformationMayHaveTheseElements.watch⟩, ⟨nasElementsGoAsSaid.watch⟩, ⟨elementsWithoutTypeStayOut.watch⟩, ⟨capabilityMayBeUsedOnTheWay.watch⟩]
  scenario := courseOfAmfDeed 1 sessionBinaryDataEncodeWhatTheyAre.respected ++ courseOfAmfDeed 2 n4MessageHasNoTransportHeader.respected ++ courseOfAmfDeed 3 n1SmMessagesMayBeThese.respected ++
    courseOfAmfDeed 4 n2SmInformationMayBeThese.respected ++ courseOfAmfDeed 5 n1InformationMayHaveTheseElements.respected ++ courseOfAmfDeed 6 nasElementsGoAsSaid.respected ++
    courseOfAmfDeed 7 elementsWithoutTypeStayOut.respected ++ courseOfAmfDeed 8 capabilityMayBeUsedOnTheWay.respected
  together := Or.inr (by decide +kernel)

def headersInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: headers and retries"
  members := [⟨originationTimestampHasItsForm.watch⟩, ⟨originationTimestampIsTrue.watch⟩, ⟨noOtherCustomHeader.watch⟩, ⟨repeatedRequestHasNewTimestamps.watch⟩,
    ⟨sessionRequestsAreNotConditional.watch⟩, ⟨failedRequestIsSentAgain.watch⟩, ⟨loadGuidesTheRetry.watch⟩, ⟨smfHandlesRepeatedRetries.watch⟩]
  scenario := courseOfAmfMessage 1 originationTimestampHasItsForm.respected ++ courseOfAmfMessage 2 originationTimestampIsTrue.respected ++ courseOfAmfMessage 3 noOtherCustomHeader.respected ++
    courseOfAmfMessage 4 repeatedRequestHasNewTimestamps.respected ++ courseOfAmfMessage 5 sessionRequestsAreNotConditional.respected ++ courseOfAmfDeed 6 failedRequestIsSentAgain.respected ++
    courseOfAmfDeed 7 loadGuidesTheRetry.respected ++ courseOfAmfDeed 8 smfHandlesRepeatedRetries.respected
  together := Or.inr (by decide +kernel)

def structuresInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: data structures and common clauses"
  members := [⟨sessionApiFollowsTheCommonClauses.watch⟩, ⟨sessionServiceUsesItsApi.watch⟩, ⟨sessionDataStructuresAreSupported.watch⟩, ⟨sessionSimpleTypesAreSupported.watch⟩,
    ⟨sessionTypesComeFromTheirSpecification.watch⟩, ⟨sessionVariablesAreSupported.watch⟩, ⟨grammarMayFeedATool.watch⟩]
  scenario := courseOfAmfDeed 1 sessionApiFollowsTheCommonClauses.respected ++ courseOfAmfDeed 2 sessionServiceUsesItsApi.respected ++ courseOfAmfDeed 3 sessionDataStructuresAreSupported.respected ++
    courseOfAmfDeed 4 sessionSimpleTypesAreSupported.respected ++ courseOfAmfDeed 5 sessionTypesComeFromTheirSpecification.respected ++ courseOfAmfDeed 6 sessionVariablesAreSupported.respected ++
    courseOfAmfDeed 7 grammarMayFeedATool.respected
  together := Or.inr (by decide +kernel)

def securityInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: authorization"
  members := [⟨sessionAccessMayBeAuthorized.watch⟩, ⟨sessionOauthIsUsedAsSaid.watch⟩, ⟨sessionScopeIsTheOnlyOne.watch⟩, ⟨sessionScopeGivesTheWholeService.watch⟩]
  scenario := courseOfAmfDeed 1 sessionAccessMayBeAuthorized.respected ++ courseOfAmfDeed 2 sessionOauthIsUsedAsSaid.respected ++ Nrf.nrfCourseOfMessage 3 sessionScopeIsTheOnlyOne.respected ++
    courseOfAmfDeed 4 sessionScopeGivesTheWholeService.respected
  together := Or.inr (by decide +kernel)

def featureTableInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: the features and what they bring"
  members := [⟨mandatorySessionFeatureIsSupported.watch⟩, ⟨sessionFeaturesAreOptional.watch⟩, ⟨supportedSessionFeatureIsCarriedOut.watch⟩, ⟨featuresFollowFromOthers.watch⟩,
    ⟨reselectionOfPeersShouldBeSupported.watch⟩, ⟨smfDoesWhatItsFeaturesAsk.watch⟩, ⟨smfIsSelectedByItsFeature.watch⟩, ⟨proceduresNeedTheFeatureOfTheConsumer.watch⟩, ⟨statusesNeedTheirFeature.watch⟩]
  scenario := courseOfAmfDeed 1 mandatorySessionFeatureIsSupported.respected ++ courseOfAmfDeed 2 sessionFeaturesAreOptional.respected ++
    courseOfAmfDeed 3 supportedSessionFeatureIsCarriedOut.respected ++ courseOfAmfDeed 4 featuresFollowFromOthers.respected ++ courseOfAmfDeed 5 reselectionOfPeersShouldBeSupported.respected ++
    courseOfAmfDeed 6 smfDoesWhatItsFeaturesAsk.respected ++ courseOfAmfDeed 7 smfIsSelectedByItsFeature.respected ++ courseOfAmfDeed 8 proceduresNeedTheFeatureOfTheConsumer.respected ++
    SmPolicy.courseOfPolicyValue 9 statusesNeedTheirFeature.respected
  together := Or.inr (by decide +kernel)

def featureNegotiationInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: how the features are told"
  members := [⟨consumersTellTheirSessionFeatures.watch⟩, ⟨smfAnswersWithTheFeatures.watch⟩, ⟨newSmfOfTheSetMayBeSilent.watch⟩, ⟨sessionFeatureMaskIsTrue.watch⟩, ⟨sessionFeaturesAreNegotiated.watch⟩]
  scenario := courseOfAmfMessage 1 consumersTellTheirSessionFeatures.respected ++ courseOfAmfMessage 2 smfAnswersWithTheFeatures.respected ++
    courseOfAmfMessage 3 newSmfOfTheSetMayBeSilent.respected ++ SmPolicy.courseOfPolicyValue 4 sessionFeatureMaskIsTrue.respected ++ courseOfAmfDeed 5 sessionFeaturesAreNegotiated.respected
  together := Or.inr (by decide +kernel)

def featureAttributesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: what exists only with a feature"
  members := [⟨sessionAttributesNeedTheirFeature.watch⟩, ⟨anchorUrisMayBeLeftOut.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 sessionAttributesNeedTheirFeature.respected ++ SmPolicy.courseOfPolicyValue 2 anchorUrisMayBeLeftOut.respected
  together := Or.inr (by decide +kernel)

def amfDutiesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: what the AMF does with what it is told"
  members := [⟨amfUsesWhatItWasTold.watch⟩, ⟨amfMayHandleSessionsSo.watch⟩, ⟨amfShouldKnowTheMme.watch⟩]
  scenario := courseOfAmfDeed 1 amfUsesWhatItWasTold.respected ++ courseOfAmfDeed 2 amfMayHandleSessionsSo.respected ++ courseOfAmfDeed 3 amfShouldKnowTheMme.respected
  together := Or.inr (by decide +kernel)

def nodeSelectionInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: how an SMF finds the other nodes"
  members := [⟨smfFindsNodesWithWhatItReceived.watch⟩, ⟨smfMayFindNodesSo.watch⟩, ⟨smfShouldFindAnchorsSo.watch⟩, ⟨delegatedSelectionNamesTheSet.watch⟩, ⟨smfDoesNotSelectSo.watch⟩,
    ⟨scpShouldSayThatNoRetryHelps.watch⟩]
  scenario := courseOfAmfDeed 1 smfFindsNodesWithWhatItReceived.respected ++ courseOfAmfDeed 2 smfMayFindNodesSo.respected ++ courseOfAmfDeed 3 smfShouldFindAnchorsSo.respected ++
    courseOfAmfDeed 4 delegatedSelectionNamesTheSet.respected ++ courseOfAmfDeed 5 smfDoesNotSelectSo.respected ++ courseOfAmfDeed 6 scpShouldSayThatNoRetryHelps.respected
  together := Or.inr (by decide +kernel)

def replacementsInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: new values in the place of old ones"
  members := [⟨newValuesReplaceTheOldOnes.watch⟩]
  scenario := courseOfAmfDeed 1 newValuesReplaceTheOldOnes.respected
  together := Or.inr (by decide +kernel)

def sessionDutiesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: what an SMF does with what it is given"
  members := [⟨smfActsOnWhatTheAmfGave.watch⟩, ⟨smfsActOnWhatTheyGiveEachOther.watch⟩, ⟨smfKeepsFromThese.watch⟩, ⟨smfIsFreeInThese.watch⟩, ⟨smfShouldActSo.watch⟩, ⟨smfShouldNotUpdateSo.watch⟩]
  scenario := courseOfAmfDeed 1 smfActsOnWhatTheAmfGave.respected ++ courseOfAmfDeed 2 smfsActOnWhatTheyGiveEachOther.respected ++ courseOfAmfDeed 3 smfKeepsFromThese.respected ++
    courseOfAmfDeed 4 smfIsFreeInThese.respected ++ courseOfAmfDeed 5 smfShouldActSo.respected ++ courseOfAmfDeed 6 smfShouldNotUpdateSo.respected
  together := Or.inr (by decide +kernel)

def offloadingDutyInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: offloading policies that change"
  members := [⟨offloadingFollowsThePolicies.watch⟩]
  scenario := courseOfAmfDeed 1 offloadingFollowsThePolicies.respected
  together := Or.inr (by decide +kernel)

def noticesInSessionsSubject : Subject where
  title := "5G SMF PDU sessions: notifications and answers"
  members := [⟨smfTellsTheAmfOfChanges.watch⟩, ⟨changedAnchorIsNamed.watch⟩, ⟨otherHsmfIsTheOneThatAnswered.watch⟩, ⟨redundancyComesBack.watch⟩, ⟨correlationIdentityComesBack.watch⟩]
  scenario := courseOfAmfDeed 1 smfTellsTheAmfOfChanges.respected ++ SmPolicy.courseOfPolicyValue 2 changedAnchorIsNamed.respected ++
    SmPolicy.courseOfPolicyValue 3 otherHsmfIsTheOneThatAnswered.respected ++ courseOfAmfMessage 4 redundancyComesBack.respected ++
    SmPolicy.courseOfPolicyValue 5 correlationIdentityComesBack.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
