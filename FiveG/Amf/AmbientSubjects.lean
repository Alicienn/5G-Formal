import FiveG.Amf.AmbientTransport
import FiveG.Amf.AmbientObjects

/-! The subjects of the rules on Namf_AIoT (29.518 6.7). Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf
open FiveG.Sbi

def aiotOperationSubject : Subject where
  title := "5G AMF ambient IoT service: operations"
  members := [⟨aiotOperationsServeTheirPurpose.watch⟩, ⟨aiotOperationsHaveTheirMethodAndUri.watch⟩, ⟨aiotApiHasOnlyItsOperation.watch⟩, ⟨aiotApiHasItsVersion.watch⟩,
    ⟨aiotDataGoWhereTheyAreWanted.watch⟩, ⟨aiotDataGoNowhereElse.watch⟩, ⟨aiotRequestsHaveTheirBody.watch⟩, ⟨aiotSuccessIsAnEmptyAnswer.watch⟩]
  scenario := courseOfAmfMessage 1 aiotOperationsServeTheirPurpose.respected ++ courseOfAmfMessage 2 aiotOperationsHaveTheirMethodAndUri.respected ++
    courseOfAmfMessage 3 aiotApiHasOnlyItsOperation.respected ++ courseOfAmfMessage 4 aiotApiHasItsVersion.respected ++ courseOfAmfDeed 5 aiotDataGoWhereTheyAreWanted.respected ++
    courseOfAmfDeed 6 aiotDataGoNowhereElse.respected ++ courseOfAmfMessage 7 aiotRequestsHaveTheirBody.respected ++ courseOfAmfMessage 8 aiotSuccessIsAnEmptyAnswer.respected
  together := Or.inr (by decide +kernel)

def aiotRedirectionSubject : Subject where
  title := "5G AMF ambient IoT service: redirection"
  members := [⟨aiotRequestsMayBeRedirected.watch⟩, ⟨aiotRedirectionGivesAnotherUri.watch⟩, ⟨aiotRedirectionByAnotherScpFollowsItsClause.watch⟩, ⟨newAiotTargetMayBeNamed.watch⟩,
    ⟨newAiotTargetIsTrue.watch⟩, ⟨otherAmfForAiotIsNamed.watch⟩, ⟨aiotRedirectionMayHaveABody.watch⟩, ⟨bodyOfAnAiotRedirectionHasItsType.watch⟩, ⟨scpNamesTheAmfForAiot.watch⟩]
  scenario := courseOfAmfMessage 1 aiotRequestsMayBeRedirected.respected ++ courseOfAmfMessage 2 aiotRedirectionGivesAnotherUri.respected ++
    courseOfAmfDeed 3 aiotRedirectionByAnotherScpFollowsItsClause.respected ++ courseOfAmfMessage 4 newAiotTargetMayBeNamed.respected ++
    courseOfAmfMessage 5 newAiotTargetIsTrue.respected ++ courseOfAmfMessage 6 otherAmfForAiotIsNamed.respected ++ courseOfAmfMessage 7 aiotRedirectionMayHaveABody.respected ++
    courseOfAmfMessage 8 bodyOfAnAiotRedirectionHasItsType.respected ++ courseOfAmfDeed 9 scpNamesTheAmfForAiot.respected
  together := Or.inr (by decide +kernel)

def aiotFailureSubject : Subject where
  title := "5G AMF ambient IoT service: failures"
  members := [⟨aiotFailureHasAListedCode.watch⟩, ⟨mandatoryAiotErrorCodesApply.watch⟩, ⟨commonAiotErrorsAreSupported.watch⟩, ⟨missingRanConnectionHasItsCode.watch⟩,
    ⟨missingRanConnectionHasItsCause.watch⟩, ⟨aiotErrorsHaveTheirType.watch⟩, ⟨aiotErrorMayHaveABody.watch⟩]
  scenario := courseOfAmfMessage 1 aiotFailureHasAListedCode.respected ++ courseOfAmfDeed 2 mandatoryAiotErrorCodesApply.respected ++ courseOfAmfDeed 3 commonAiotErrorsAreSupported.respected ++
    courseOfAmfMessage 4 missingRanConnectionHasItsCode.respected ++ courseOfAmfMessage 5 missingRanConnectionHasItsCause.respected ++
    courseOfAmfMessage 6 aiotErrorsHaveTheirType.respected ++ courseOfAmfMessage 7 aiotErrorMayHaveABody.respected
  together := Or.inr (by decide +kernel)

def aiotFormatSubject : Subject where
  title := "5G AMF ambient IoT service: media types and binary data"
  members := [⟨aiotBodiesHaveTheirMediaType.watch⟩, ⟨aiotMultipartIsWellFormed.watch⟩, ⟨aiotRootNeedsNoStartParameter.watch⟩, ⟨aiotBinaryDataComeInTheirPart.watch⟩, ⟨aiotBinaryPartIsNgap.watch⟩,
    ⟨aiotFormatsAreSupported.watch⟩, ⟨aiotBinaryPartHasItsElement.watch⟩]
  scenario := courseOfAmfMessage 1 aiotBodiesHaveTheirMediaType.respected ++ courseOfAmfMessage 2 aiotMultipartIsWellFormed.respected ++
    courseOfAmfMessage 3 aiotRootNeedsNoStartParameter.respected ++ courseOfAmfMessage 4 aiotBinaryDataComeInTheirPart.respected ++ courseOfAmfMessage 5 aiotBinaryPartIsNgap.respected ++
    courseOfAmfDeed 6 aiotFormatsAreSupported.respected ++ courseOfAmfDeed 7 aiotBinaryPartHasItsElement.respected
  together := Or.inr (by decide +kernel)

def aiotUseSubject : Subject where
  title := "5G AMF ambient IoT service: use of the API"
  members := [⟨mandatoryHeadersOfAiotAreSupported.watch⟩, ⟨optionalHeadersOfAiotMayBeSupported.watch⟩, ⟨aiotApiFollowsTheCommonClauses.watch⟩, ⟨aiotServiceUsesItsApi.watch⟩,
    ⟨aiotStructuresAreSupported.watch⟩, ⟨aiotAnswerCodesAreSupported.watch⟩, ⟨reusedAiotTypesComeFromTheirSpecification.watch⟩, ⟨aiotTypesAreSupported.watch⟩]
  scenario := courseOfAmfDeed 1 mandatoryHeadersOfAiotAreSupported.respected ++ courseOfAmfDeed 2 optionalHeadersOfAiotMayBeSupported.respected ++
    courseOfAmfDeed 3 aiotApiFollowsTheCommonClauses.respected ++ courseOfAmfDeed 4 aiotServiceUsesItsApi.respected ++ courseOfAmfDeed 5 aiotStructuresAreSupported.respected ++
    courseOfAmfDeed 6 aiotAnswerCodesAreSupported.respected ++ courseOfAmfDeed 7 reusedAiotTypesComeFromTheirSpecification.respected ++ courseOfAmfDeed 8 aiotTypesAreSupported.respected
  together := Or.inr (by decide +kernel)

def aiotSecuritySubject : Subject where
  title := "5G AMF ambient IoT service: security"
  members := [⟨aiotAccessMayBeAuthorized.watch⟩, ⟨aiotOauthIsUsedAsSaid.watch⟩, ⟨aiotTokenIsObtainedFirst.watch⟩, ⟨aiotHasOneScope.watch⟩, ⟨aiotScopeGivesTheWholeService.watch⟩]
  scenario := courseOfAmfDeed 1 aiotAccessMayBeAuthorized.respected ++ courseOfAmfDeed 2 aiotOauthIsUsedAsSaid.respected ++ courseOfAmfDeed 3 aiotTokenIsObtainedFirst.respected ++
    Nrf.nrfCourseOfMessage 4 aiotHasOneScope.respected ++ courseOfAmfDeed 5 aiotScopeGivesTheWholeService.respected
  together := Or.inr (by decide +kernel)

def aiotObjectSubject : Subject where
  title := "5G AMF ambient IoT service: objects"
  members := [⟨aiotObjectsHaveTheirAttributes.watch⟩, ⟨aiotFeaturesAreToldWhenNegotiated.watch⟩, ⟨aiotFeaturesAreNotToldOtherwise.watch⟩, ⟨aiotDeviceIdentityMayBeGiven.watch⟩,
    ⟨aiotAttributesSayWhatIsKnown.watch⟩, ⟨aiotfGeneratesTheCorrelation.watch⟩, ⟨aiotCorrelationIsUnique.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 aiotObjectsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 aiotFeaturesAreToldWhenNegotiated.respected ++
    SmPolicy.courseOfPolicyValue 3 aiotFeaturesAreNotToldOtherwise.respected ++ SmPolicy.courseOfPolicyValue 4 aiotDeviceIdentityMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 5 aiotAttributesSayWhatIsKnown.respected ++ courseOfAmfDeed 6 aiotfGeneratesTheCorrelation.respected ++ courseOfAmfDeed 7 aiotCorrelationIsUnique.respected
  together := Or.inr (by decide +kernel)

def aiotKindSubject : Subject where
  title := "5G AMF ambient IoT service: kinds of messages"
  members := [⟨aiotMessageTypeIsWrittenWithItsMeaning.watch⟩, ⟨aiotMessageTypeIsReadWithItsMeaning.watch⟩, ⟨aiotMessageTypeIsInItsTable.watch⟩, ⟨aiotKindMayStandInItsMessage.watch⟩,
    ⟨aiotKindStandsOnlyInItsMessage.watch⟩, ⟨aiotProcedureCodeIsThatOfTheMessage.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 aiotMessageTypeIsWrittenWithItsMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 aiotMessageTypeIsReadWithItsMeaning.respected ++
    SmPolicy.courseOfPolicyValue 3 aiotMessageTypeIsInItsTable.respected ++ courseOfAmfMessage 4 aiotKindMayStandInItsMessage.respected ++
    courseOfAmfMessage 5 aiotKindStandsOnlyInItsMessage.respected ++ courseOfAmfMessage 6 aiotProcedureCodeIsThatOfTheMessage.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
