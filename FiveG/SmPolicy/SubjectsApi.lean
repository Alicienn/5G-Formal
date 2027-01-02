import FiveG.SmPolicy.Api
import FiveG.SmPolicy.Errors
import FiveG.SmPolicy.Features

/-! The subjects of the session policy control service on its messages, errors and features. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy
open FiveG.Sbi

def policyRequestsSubject : Subject where
  title := "5G session policies: requests and URIs"
  members := [⟨operationsServeTheirPurpose.watch⟩, ⟨policyOperationsHaveTheirMethodAndUri.watch⟩, ⟨policyApiHasItsVersion.watch⟩, ⟨policyIsAddressedByItsId.watch⟩, ⟨policyIdIsUnique.watch⟩,
    ⟨policyRequestsHaveNoQuery.watch⟩, ⟨policyMessagesHaveTheirBody.watch⟩, ⟨deletionMayHaveABody.watch⟩, ⟨bodyOfADeletionHasItsType.watch⟩, ⟨somePolicyMessagesHaveNoBody.watch⟩]
  scenario := courseOfPolicyMessage 1 operationsServeTheirPurpose.respected ++ courseOfPolicyMessage 2 policyOperationsHaveTheirMethodAndUri.respected ++ courseOfPolicyMessage 3 policyApiHasItsVersion.respected ++
    courseOfPolicyMessage 4 policyIsAddressedByItsId.respected ++ courseOfPolicyDeed 5 policyIdIsUnique.respected ++ courseOfPolicyMessage 6 policyRequestsHaveNoQuery.respected ++
    courseOfPolicyMessage 7 policyMessagesHaveTheirBody.respected ++ courseOfPolicyMessage 8 deletionMayHaveABody.respected ++ courseOfPolicyMessage 9 bodyOfADeletionHasItsType.respected ++
    courseOfPolicyMessage 10 somePolicyMessagesHaveNoBody.respected
  together := Or.inr (by decide +kernel)

def policyAnswersSubject : Subject where
  title := "5G session policies: status codes and redirections"
  members := [⟨policySuccessHasItsCode.watch⟩, ⟨createdPolicyIsAtItsUri.watch⟩, ⟨answerTellsTheOutcomeOfTheUpdate.watch⟩, ⟨policyFailureHasAListedCode.watch⟩, ⟨mandatoryErrorCodesApply.watch⟩,
    ⟨bindingOfAnotherPcfIsReturned.watch⟩, ⟨bindingIsReturnedOnlyWithSamePcf.watch⟩, ⟨policyRequestsMayBeRedirected.watch⟩, ⟨redirectionNeedsItsFeature.watch⟩, ⟨policyRedirectionGivesAnotherUri.watch⟩,
    ⟨newPolicyTargetMayBeNamed.watch⟩, ⟨newPolicyTargetIsTrue.watch⟩, ⟨redirectionMayHaveABody.watch⟩, ⟨bodyOfARedirectionHasItsType.watch⟩]
  scenario := courseOfPolicyMessage 1 policySuccessHasItsCode.respected ++ courseOfPolicyMessage 2 createdPolicyIsAtItsUri.respected ++ courseOfPolicyMessage 3 answerTellsTheOutcomeOfTheUpdate.respected ++
    courseOfPolicyMessage 4 policyFailureHasAListedCode.respected ++ courseOfPolicyDeed 5 mandatoryErrorCodesApply.respected ++ courseOfPolicyMessage 6 bindingOfAnotherPcfIsReturned.respected ++
    courseOfPolicyMessage 7 bindingIsReturnedOnlyWithSamePcf.respected ++ courseOfPolicyMessage 8 policyRequestsMayBeRedirected.respected ++ courseOfPolicyMessage 9 redirectionNeedsItsFeature.respected ++
    courseOfPolicyMessage 10 policyRedirectionGivesAnotherUri.respected ++ courseOfPolicyMessage 11 newPolicyTargetMayBeNamed.respected ++ courseOfPolicyMessage 12 newPolicyTargetIsTrue.respected ++
    courseOfPolicyMessage 13 redirectionMayHaveABody.respected ++ courseOfPolicyMessage 14 bodyOfARedirectionHasItsType.respected
  together := Or.inr (by decide +kernel)

def policyHttpSubject : Subject where
  title := "5G session policies: headers, common clauses and security"
  members := [⟨policyBodiesHaveTheirMediaType.watch⟩, ⟨problemDetailsExplainAnError.watch⟩, ⟨mandatoryCustomHeadersAreSupported.watch⟩, ⟨otherCustomHeadersMayBeSupported.watch⟩,
    ⟨originationTimestampIsTheStartOfTheRequest.watch⟩, ⟨policyApiFollowsTheCommonClauses.watch⟩, ⟨policyTokenIsObtainedFirst.watch⟩, ⟨policyAccessIsAuthorized.watch⟩, ⟨policyApiHasOneScope.watch⟩]
  scenario := courseOfPolicyMessage 1 policyBodiesHaveTheirMediaType.respected ++ courseOfPolicyMessage 2 problemDetailsExplainAnError.respected ++
    courseOfPolicyDeed 3 mandatoryCustomHeadersAreSupported.respected ++ courseOfPolicyDeed 4 otherCustomHeadersMayBeSupported.respected ++
    courseOfPolicyMessage 5 originationTimestampIsTheStartOfTheRequest.respected ++ courseOfPolicyDeed 6 policyApiFollowsTheCommonClauses.respected ++
    courseOfPolicyDeed 7 policyTokenIsObtainedFirst.respected ++ courseOfPolicyDeed 8 policyAccessIsAuthorized.respected ++ courseOfPolicyDeed 9 policyApiHasOneScope.respected
  together := Or.inr (by decide +kernel)

def policyErrorsSubject : Subject where
  title := "5G session policies: application errors"
  members := [⟨policyReasonHasItsCode.watch⟩, ⟨policyCauseIsGiven.watch⟩, ⟨policyCauseMayBeGiven.watch⟩, ⟨policyErrorMeansWhatItSays.watch⟩, ⟨policyErrorsBecome5gsmCauses.watch⟩,
    ⟨conflictingUeRequestIsRejected.watch⟩, ⟨permanentFailureIsNotTriedAgain.watch⟩, ⟨temporaryFailureMayBeTriedAgain.watch⟩]
  scenario := courseOfPolicyMessage 1 policyReasonHasItsCode.respected ++ courseOfPolicyMessage 2 policyCauseIsGiven.respected ++ courseOfPolicyMessage 3 policyCauseMayBeGiven.respected ++
    courseOfPolicyMessage 4 policyErrorMeansWhatItSays.respected ++ courseOfPolicyDeed 5 policyErrorsBecome5gsmCauses.respected ++ courseOfPolicyDeed 6 conflictingUeRequestIsRejected.respected ++
    courseOfPolicyDeed 7 permanentFailureIsNotTriedAgain.respected ++ courseOfPolicyDeed 8 temporaryFailureMayBeTriedAgain.respected
  together := Or.inr (by decide +kernel)

def policyFeaturesSubject : Subject where
  title := "5G session policies: features"
  members := [⟨featureMaskIsTrue.watch⟩, ⟨featuresBringThoseTheyNeed.watch⟩, ⟨satelliteReportsNeedMoreFeatures.watch⟩, ⟨policyFeaturesAreOptional.watch⟩, ⟨supportedPolicyFeatureIsCarriedOut.watch⟩,
    ⟨pcfActsOnTheFeaturesOfTheSmf.watch⟩, ⟨pcfMayUseTheFeaturesOfTheSmf.watch⟩, ⟨interworkingFeaturesStayThere.watch⟩, ⟨typesNeedTheirFeature.watch⟩, ⟨requestAttributesNeedTheirFeature.watch⟩,
    ⟨decisionAttributesNeedTheirFeature.watch⟩, ⟨valuesNeedTheirFeature.watch⟩, ⟨valuesOfOtherTypesNeedTheirFeature.watch⟩]
  scenario := courseOfPolicyValue 1 featureMaskIsTrue.respected ++ courseOfPolicyValue 2 featuresBringThoseTheyNeed.respected ++ courseOfPolicyValue 3 satelliteReportsNeedMoreFeatures.respected ++
    courseOfPolicyDeed 4 policyFeaturesAreOptional.respected ++ courseOfPolicyDeed 5 supportedPolicyFeatureIsCarriedOut.respected ++ courseOfPolicyDeed 6 pcfActsOnTheFeaturesOfTheSmf.respected ++
    courseOfPolicyDeed 7 pcfMayUseTheFeaturesOfTheSmf.respected ++ courseOfPolicyDeed 8 interworkingFeaturesStayThere.respected ++ courseOfPolicyValue 9 typesNeedTheirFeature.respected ++
    courseOfPolicyValue 10 requestAttributesNeedTheirFeature.respected ++ courseOfPolicyValue 11 decisionAttributesNeedTheirFeature.respected ++ courseOfPolicyValue 12 valuesNeedTheirFeature.respected ++
    courseOfPolicyValue 13 valuesOfOtherTypesNeedTheirFeature.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
