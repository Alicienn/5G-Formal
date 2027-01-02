import FiveG.Amf.Features
import FiveG.Amf.Api
import FiveG.Amf.Errors
import FiveG.Amf.Transport
import FiveG.Amf.Deeds

/-! The subjects of the rules on the messages of the communication service of the AMF. Each subject has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Amf
open FiveG.Sbi

def commFeaturesSubject : Subject where
  title := "5G AMF communication: features"
  members := [⟨mandatoryFeatureIsSupported.watch⟩, ⟨commFeaturesAreOptional.watch⟩, ⟨supportedCommFeatureIsCarriedOut.watch⟩, ⟨capabilityIsToldByItsFeature.watch⟩, ⟨analyticsSubscriptionsMoveOrEnd.watch⟩]
  scenario := courseOfAmfDeed 1 mandatoryFeatureIsSupported.respected ++ courseOfAmfDeed 2 commFeaturesAreOptional.respected ++ courseOfAmfDeed 3 supportedCommFeatureIsCarriedOut.respected ++
    courseOfAmfDeed 4 capabilityIsToldByItsFeature.respected ++ courseOfAmfDeed 5 analyticsSubscriptionsMoveOrEnd.respected
  together := Or.inr (by decide +kernel)

def featureNegotiationSubject : Subject where
  title := "5G AMF communication: negotiation of features"
  members := [⟨consumerTellsItsFeatures.watch⟩, ⟨amfAnswersWithTheFeatures.watch⟩, ⟨commFeatureMaskIsTrue.watch⟩, ⟨multihopRelayBringsProSe.watch⟩, ⟨negotiationFollowsItsClause.watch⟩]
  scenario := courseOfAmfMessage 1 consumerTellsItsFeatures.respected ++ courseOfAmfMessage 2 amfAnswersWithTheFeatures.respected ++ SmPolicy.courseOfPolicyValue 3 commFeatureMaskIsTrue.respected ++
    SmPolicy.courseOfPolicyValue 4 multihopRelayBringsProSe.respected ++ courseOfAmfDeed 5 negotiationFollowsItsClause.respected
  together := Or.inr (by decide +kernel)

def featureBoundsSubject : Subject where
  title := "5G AMF communication: what exists only with a feature"
  members := [⟨attributesNeedTheirFeature.watch⟩, ⟨classesNeedTheirFeature.watch⟩, ⟨radioCapabilitiesMayBeLeftOut.watch⟩, ⟨rangesMayTellTheAreaOfValidity.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 attributesNeedTheirFeature.respected ++ SmPolicy.courseOfPolicyValue 2 classesNeedTheirFeature.respected ++ SmPolicy.courseOfPolicyValue 3
    radioCapabilitiesMayBeLeftOut.respected ++ courseOfAmfDeed 4 rangesMayTellTheAreaOfValidity.respected
  together := Or.inr (by decide +kernel)

def commUrisSubject : Subject where
  title := "5G AMF communication: operations and URIs"
  members := [⟨commOperationsServeTheirPurpose.watch⟩, ⟨commOperationsHaveTheirMethodAndUri.watch⟩, ⟨commResourcesHaveOnlyTheirOperations.watch⟩, ⟨commApiHasItsVersion.watch⟩,
    ⟨someCommRequestsHaveNoQuery.watch⟩, ⟨commSubscriptionIsAddressedByItsUri.watch⟩, ⟨storedMessageIsNotAddressed.watch⟩, ⟨storedMessageUriOnlyMatchesFailures.watch⟩,
    ⟨commResourcesFollowTheirArchetype.watch⟩]
  scenario := courseOfAmfMessage 1 commOperationsServeTheirPurpose.respected ++ courseOfAmfMessage 2 commOperationsHaveTheirMethodAndUri.respected ++ courseOfAmfMessage 3
    commResourcesHaveOnlyTheirOperations.respected ++ courseOfAmfMessage 4 commApiHasItsVersion.respected ++ courseOfAmfMessage 5 someCommRequestsHaveNoQuery.respected ++ courseOfAmfMessage 6
    commSubscriptionIsAddressedByItsUri.respected ++ courseOfAmfMessage 7 storedMessageIsNotAddressed.respected ++ courseOfAmfDeed 8 storedMessageUriOnlyMatchesFailures.respected ++
    courseOfAmfDeed 9 commResourcesFollowTheirArchetype.respected
  together := Or.inr (by decide +kernel)

def ueContextIdSubject : Subject where
  title := "5G AMF communication: identity of the UE in the URI"
  members := [⟨ueIsNamedByTheRightIdentity.watch⟩, ⟨emergencyUeIsNamedByItsPei.watch⟩, ⟨otherUesAreNamedByTheirSupi.watch⟩, ⟨correlationIdentityMayNameTheUe.watch⟩, ⟨correlationIdentityIsForLcsOnly.watch⟩]
  scenario := courseOfAmfMessage 1 ueIsNamedByTheRightIdentity.respected ++ courseOfAmfMessage 2 emergencyUeIsNamedByItsPei.respected ++ courseOfAmfMessage 3 otherUesAreNamedByTheirSupi.respected ++
    courseOfAmfMessage 4 correlationIdentityMayNameTheUe.respected ++ courseOfAmfMessage 5 correlationIdentityIsForLcsOnly.respected
  together := Or.inr (by decide +kernel)

def commBodiesSubject : Subject where
  title := "5G AMF communication: bodies and success"
  members := [⟨commMessagesHaveTheirBody.watch⟩, ⟨messageSubscriptionHasItsBody.watch⟩, ⟨messageSubscriptionSaysWhatItWants.watch⟩, ⟨transferHasItsMessages.watch⟩, ⟨someCommMessagesHaveNoBody.watch⟩,
    ⟨commSuccessHasItsCode.watch⟩, ⟨answerToN2InformationHasABodyWhenNeeded.watch⟩, ⟨createdCommResourceIsAtItsUri.watch⟩, ⟨storedMessageHasAUri.watch⟩, ⟨otherTargetAmfIsNamed.watch⟩,
    ⟨namedTargetAmfServesTheContext.watch⟩, ⟨transferAnswerTellsItsOutcome.watch⟩, ⟨transferCauseFitsItsCode.watch⟩]
  scenario := courseOfAmfMessage 1 commMessagesHaveTheirBody.respected ++ courseOfAmfMessage 2 messageSubscriptionHasItsBody.respected ++ courseOfAmfMessage 3 messageSubscriptionSaysWhatItWants.respected
    ++ courseOfAmfMessage 4 transferHasItsMessages.respected ++ courseOfAmfMessage 5 someCommMessagesHaveNoBody.respected ++ courseOfAmfMessage 6 commSuccessHasItsCode.respected ++
    courseOfAmfMessage 7 answerToN2InformationHasABodyWhenNeeded.respected ++ courseOfAmfMessage 8 createdCommResourceIsAtItsUri.respected ++ courseOfAmfMessage 9 storedMessageHasAUri.respected
    ++ courseOfAmfMessage 10 otherTargetAmfIsNamed.respected ++ courseOfAmfMessage 11 namedTargetAmfServesTheContext.respected ++ courseOfAmfMessage 12 transferAnswerTellsItsOutcome.respected ++
    courseOfAmfMessage 13 transferCauseFitsItsCode.respected
  together := Or.inr (by decide +kernel)

def commRedirectionSubject : Subject where
  title := "5G AMF communication: redirection"
  members := [⟨commRequestsMayBeRedirected.watch⟩, ⟨commRedirectionGivesAnotherUri.watch⟩, ⟨redirectionStaysInTheSet.watch⟩, ⟨newCommTargetMayBeNamed.watch⟩, ⟨newCommTargetIsTrue.watch⟩,
    ⟨otherAmfOfTheSetIsNamed.watch⟩, ⟨commRedirectionMayHaveABody.watch⟩, ⟨bodyOfACommRedirectionHasItsType.watch⟩, ⟨plannedMaintenanceRedirectsOnce.watch⟩, ⟨scpNamesTheReselectedAmf.watch⟩]
  scenario := courseOfAmfMessage 1 commRequestsMayBeRedirected.respected ++ courseOfAmfMessage 2 commRedirectionGivesAnotherUri.respected ++ courseOfAmfMessage 3 redirectionStaysInTheSet.respected ++
    courseOfAmfMessage 4 newCommTargetMayBeNamed.respected ++ courseOfAmfMessage 5 newCommTargetIsTrue.respected ++ courseOfAmfMessage 6 otherAmfOfTheSetIsNamed.respected ++ courseOfAmfMessage 7
    commRedirectionMayHaveABody.respected ++ courseOfAmfMessage 8 bodyOfACommRedirectionHasItsType.respected ++ courseOfAmfMessage 9 plannedMaintenanceRedirectsOnce.respected ++ courseOfAmfDeed
    10 scpNamesTheReselectedAmf.respected
  together := Or.inr (by decide +kernel)

def commFailureCodesSubject : Subject where
  title := "5G AMF communication: codes of failures"
  members := [⟨commFailureHasAListedCode.watch⟩, ⟨mandatoryCommErrorCodesApply.watch⟩]
  scenario := courseOfAmfMessage 1 commFailureHasAListedCode.respected ++ courseOfAmfDeed 2 mandatoryCommErrorCodesApply.respected
  together := Or.inr (by decide +kernel)

def commReasonsSubject : Subject where
  title := "5G AMF communication: application errors"
  members := [⟨commReasonHasItsCode.watch⟩, ⟨commCauseIsGiven.watch⟩, ⟨commCauseMayBeGiven.watch⟩, ⟨commErrorMeansWhatItSays.watch⟩, ⟨ongoingHandoverMayRejectTheAssignment.watch⟩,
    ⟨assignmentMayGoOnDuringAHandover.watch⟩, ⟨commonErrorsMayBeUsedToo.watch⟩]
  scenario := courseOfAmfMessage 1 commReasonHasItsCode.respected ++ courseOfAmfMessage 2 commCauseIsGiven.respected ++ courseOfAmfMessage 3 commCauseMayBeGiven.respected ++ courseOfAmfMessage 4
    commErrorMeansWhatItSays.respected ++ courseOfAmfMessage 5 ongoingHandoverMayRejectTheAssignment.respected ++ courseOfAmfMessage 6 assignmentMayGoOnDuringAHandover.respected ++
    courseOfAmfMessage 7 commonErrorsMayBeUsedToo.respected
  together := Or.inr (by decide +kernel)

def commErrorBodiesSubject : Subject where
  title := "5G AMF communication: bodies of errors"
  members := [⟨problemDetailsAreLeftToProxies.watch⟩, ⟨otherCommErrorsHaveTheirType.watch⟩, ⟨refusalOfAnN1MessageHasDetails.watch⟩, ⟨unauthorizedSubscriptionHasDetails.watch⟩]
  scenario := courseOfAmfMessage 1 problemDetailsAreLeftToProxies.respected ++ courseOfAmfMessage 2 otherCommErrorsHaveTheirType.respected ++ courseOfAmfMessage 3 refusalOfAnN1MessageHasDetails.respected
    ++ courseOfAmfMessage 4 unauthorizedSubscriptionHasDetails.respected
  together := Or.inr (by decide +kernel)

def commMediaSubject : Subject where
  title := "5G AMF communication: media types and multipart messages"
  members := [⟨commBodiesHaveTheirMediaType.watch⟩, ⟨commMultipartIsWellFormed.watch⟩, ⟨binaryDataComeInTheirPart.watch⟩, ⟨rootNeedsNoStartParameter.watch⟩, ⟨binaryPartsHaveTheirSubtype.watch⟩,
    ⟨commContentTypesAreSupported.watch⟩, ⟨multipartIsSupportedWhereNeeded.watch⟩, ⟨binaryDataEncodeWhatTheyAre.watch⟩, ⟨n1MessagesMayEncodeTheseMessages.watch⟩, ⟨gtpcMessagesMayBeThese.watch⟩]
  scenario := courseOfAmfMessage 1 commBodiesHaveTheirMediaType.respected ++ courseOfAmfMessage 2 commMultipartIsWellFormed.respected ++ courseOfAmfMessage 3 binaryDataComeInTheirPart.respected ++
    courseOfAmfMessage 4 rootNeedsNoStartParameter.respected ++ courseOfAmfMessage 5 binaryPartsHaveTheirSubtype.respected ++ courseOfAmfDeed 6 commContentTypesAreSupported.respected ++
    courseOfAmfDeed 7 multipartIsSupportedWhereNeeded.respected ++ courseOfAmfDeed 8 binaryDataEncodeWhatTheyAre.respected ++ courseOfAmfDeed 9 n1MessagesMayEncodeTheseMessages.respected ++
    courseOfAmfDeed 10 gtpcMessagesMayBeThese.respected
  together := Or.inr (by decide +kernel)

def commCommonClausesSubject : Subject where
  title := "5G AMF communication: what the common clauses say"
  members := [⟨noCustomHeaderOfTheService.watch⟩, ⟨commApiFollowsTheCommonClauses.watch⟩, ⟨communicationUsesItsApi.watch⟩, ⟨commDataStructuresAreSupported.watch⟩, ⟨commSimpleTypesAreSupported.watch⟩,
    ⟨reusedTypesComeFromTheirSpecification.watch⟩, ⟨uriVariablesAreSupported.watch⟩]
  scenario := courseOfAmfMessage 1 noCustomHeaderOfTheService.respected ++ courseOfAmfDeed 2 commApiFollowsTheCommonClauses.respected ++ courseOfAmfDeed 3 communicationUsesItsApi.respected ++
    courseOfAmfDeed 4 commDataStructuresAreSupported.respected ++ courseOfAmfDeed 5 commSimpleTypesAreSupported.respected ++ courseOfAmfDeed 6 reusedTypesComeFromTheirSpecification.respected ++
    courseOfAmfDeed 7 uriVariablesAreSupported.respected
  together := Or.inr (by decide +kernel)

def commSecuritySubject : Subject where
  title := "5G AMF communication: security"
  members := [⟨commAccessMayBeAuthorized.watch⟩, ⟨commOauthIsUsedAsSaid.watch⟩, ⟨commTokenIsObtainedFirst.watch⟩, ⟨commScopesAreTheDefinedOnes.watch⟩, ⟨scopeGivesItsOperations.watch⟩,
    ⟨scopeGivesNothingElse.watch⟩]
  scenario := courseOfAmfDeed 1 commAccessMayBeAuthorized.respected ++ courseOfAmfDeed 2 commOauthIsUsedAsSaid.respected ++ courseOfAmfDeed 3 commTokenIsObtainedFirst.respected ++ Nrf.nrfCourseOfMessage 4
    commScopesAreTheDefinedOnes.respected ++ courseOfAmfDeed 5 scopeGivesItsOperations.respected ++ courseOfAmfDeed 6 scopeGivesNothingElse.respected
  together := Or.inr (by decide +kernel)

def transferDeedsSubject : Subject where
  title := "5G AMF communication: what becomes of messages"
  members := [⟨messagesAreTreatedAsAsked.watch⟩, ⟨idleUeIsSpared.watch⟩, ⟨messagesMayBeStored.watch⟩, ⟨sendingSmfIsFoundInTheContainer.watch⟩, ⟨pagingPolicyIsMapped.watch⟩,
    ⟨lmfFindsTheConnectionFromTheSupi.watch⟩, ⟨throttledConsumerWaits.watch⟩, ⟨higherPriorityPagingIsRespected.watch⟩, ⟨failureIsMatchedByItsUri.watch⟩, ⟨someAttributesAreIgnored.watch⟩,
    ⟨warningCentreMayBeRecognised.watch⟩]
  scenario := courseOfAmfDeed 1 messagesAreTreatedAsAsked.respected ++ courseOfAmfDeed 2 idleUeIsSpared.respected ++ courseOfAmfDeed 3 messagesMayBeStored.respected ++ courseOfAmfDeed 4
    sendingSmfIsFoundInTheContainer.respected ++ courseOfAmfDeed 5 pagingPolicyIsMapped.respected ++ courseOfAmfDeed 6 lmfFindsTheConnectionFromTheSupi.respected ++ courseOfAmfDeed 7
    throttledConsumerWaits.respected ++ courseOfAmfDeed 8 higherPriorityPagingIsRespected.respected ++ courseOfAmfDeed 9 failureIsMatchedByItsUri.respected ++ courseOfAmfDeed 10
    someAttributesAreIgnored.respected ++ courseOfAmfDeed 11 warningCentreMayBeRecognised.respected
  together := Or.inr (by decide +kernel)

def warningDeedsSubject : Subject where
  title := "5G AMF communication: public warning"
  members := [⟨warningAnswersMayBeProcessed.watch⟩, ⟨emptyAreasMayBeTold.watch⟩, ⟨messageTypeComesFirst.watch⟩]
  scenario := courseOfAmfDeed 1 warningAnswersMayBeProcessed.respected ++ courseOfAmfDeed 2 emptyAreasMayBeTold.respected ++ courseOfAmfDeed 3 messageTypeComesFirst.respected
  together := Or.inr (by decide +kernel)

def contextDeedsSubject : Subject where
  title := "5G AMF communication: the context of a UE between two AMFs"
  members := [⟨receivedContextIsUsed.watch⟩, ⟨policyEventsReachTheSmf.watch⟩, ⟨sessionContextIsMovedAbroad.watch⟩, ⟨unsupportedSessionsStay.watch⟩, ⟨contextIsGivenAsSaid.watch⟩,
    ⟨servingSliceIsMapped.watch⟩, ⟨capabilityIdentityIsDeleted.watch⟩, ⟨policyBindingsHaveTheirAttribute.watch⟩, ⟨homeKeyIsForTheHomeNetwork.watch⟩, ⟨receivedContextMayHelp.watch⟩,
    ⟨sessionIsReleasedWithoutVsmfChange.watch⟩, ⟨intermediateFunctionIsNamed.watch⟩, ⟨unacceptedSessionHasItsCause.watch⟩]
  scenario := courseOfAmfDeed 1 receivedContextIsUsed.respected ++ courseOfAmfDeed 2 policyEventsReachTheSmf.respected ++ courseOfAmfDeed 3 sessionContextIsMovedAbroad.respected ++ courseOfAmfDeed 4
    unsupportedSessionsStay.respected ++ courseOfAmfDeed 5 contextIsGivenAsSaid.respected ++ courseOfAmfDeed 6 servingSliceIsMapped.respected ++ courseOfAmfDeed 7
    capabilityIdentityIsDeleted.respected ++ courseOfAmfDeed 8 policyBindingsHaveTheirAttribute.respected ++ courseOfAmfDeed 9 homeKeyIsForTheHomeNetwork.respected ++ courseOfAmfDeed 10
    receivedContextMayHelp.respected ++ courseOfAmfDeed 11 sessionIsReleasedWithoutVsmfChange.respected ++ courseOfAmfDeed 12 intermediateFunctionIsNamed.respected ++ courseOfAmfDeed 13
    unacceptedSessionHasItsCause.respected
  together := Or.inr (by decide +kernel)

def serviceDeedsSubject : Subject where
  title := "5G AMF communication: bearers, subscriptions and notifications"
  members := [⟨bearersAreReleasedAsAsked.watch⟩, ⟨aPartOfTheBearersMayBeAssigned.watch⟩, ⟨bearersOfAHandoverCount.watch⟩, ⟨subscriptionIsReplacedWhole.watch⟩, ⟨subscriptionIsDeleted.watch⟩,
    ⟨statusChangeIsNotified.watch⟩, ⟨callbackMayComeFromTheNrf.watch⟩, ⟨failureNoticeHasOneOfItsCauses.watch⟩]
  scenario := courseOfAmfDeed 1 bearersAreReleasedAsAsked.respected ++ courseOfAmfDeed 2 aPartOfTheBearersMayBeAssigned.respected ++ courseOfAmfDeed 3 bearersOfAHandoverCount.respected ++ courseOfAmfDeed
    4 subscriptionIsReplacedWhole.respected ++ courseOfAmfDeed 5 subscriptionIsDeleted.respected ++ courseOfAmfDeed 6 statusChangeIsNotified.respected ++ courseOfAmfDeed 7
    callbackMayComeFromTheNrf.respected ++ courseOfAmfMessage 8 failureNoticeHasOneOfItsCauses.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
