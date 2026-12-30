import FiveG.Nrf.BootstrapApi
import FiveG.Nrf.Pairs

/-! The subjects of the APIs of the NRF (29.510 6.1, 6.3 and 6.4). Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Nrf
open FiveG.Sbi

def apiCommonsSubject : Subject where
  title := "5G NRF APIs: version, common clauses, media types and entity tags"
  members := [⟨nfmUriHasVersionOne.watch⟩, ⟨commonClausesAreApplied.watch⟩, ⟨gzipShouldBeSupported.watch⟩, ⟨contentTypesAreSupported.watch⟩, ⟨bodyHasItsMediaType.watch⟩, ⟨entityTagIsStrong.watch⟩, ⟨entityTagShouldBeGiven.watch⟩, ⟨readingMayHaveAnEntityTag.watch⟩, ⟨heartBeatAnswerHasNoEntityTag.watch⟩]
  scenario := nrfCourseOfMessage 1 nfmUriHasVersionOne.respected ++ nrfCourseOf 2 commonClausesAreApplied.respected ++ nrfCourseOf 3 gzipShouldBeSupported.respected ++ nrfCourseOf 4 contentTypesAreSupported.respected ++ nrfCourseOfMessage 5 bodyHasItsMediaType.respected ++ nrfCourseOfMessage 6 entityTagIsStrong.respected ++ nrfCourseOfMessage 7 entityTagShouldBeGiven.respected ++ nrfCourseOfMessage 8 readingMayHaveAnEntityTag.respected ++ nrfCourseOfMessage 9 heartBeatAnswerHasNoEntityTag.respected
  together := Or.inr (by decide +kernel)

def instanceListSubject : Subject where
  title := "5G NRF APIs: the list of NF instances and its pages"
  members := [⟨limitGoesWithType.watch⟩, ⟨pagesExcludeLimit.watch⟩, ⟨pageParametersComeTogether.watch⟩, ⟨nfmQueryParametersHaveTheirForm.watch⟩, ⟨samePageGivesTheSameItems.watch⟩, ⟨listEntityTagFollowsTheList.watch⟩, ⟨emptyListHasOnlySelf.watch⟩, ⟨otherTagMeansAnotherList.watch⟩, ⟨pagingMayRestart.watch⟩]
  scenario := nrfCourseOfMessage 1 limitGoesWithType.respected ++ nrfCourseOfMessage 2 pagesExcludeLimit.respected ++ nrfCourseOfMessage 3 pageParametersComeTogether.respected ++ nrfCourseOfMessage 4 nfmQueryParametersHaveTheirForm.respected ++ nrfCourseOfMessage 5 samePageGivesTheSameItems.respected ++ nrfCourseOfMessage 6 listEntityTagFollowsTheList.respected ++ nrfCourseOfMessage 7 emptyListHasOnlySelf.respected ++ nrfCourseOf 8 otherTagMeansAnotherList.respected ++ nrfCourseOf 9 pagingMayRestart.respected
  together := Or.inr (by decide +kernel)

def apiHeadersSubject : Subject where
  title := "5G NRF APIs: headers, redirections and application errors"
  members := [⟨requesterFeaturesAreTold.watch⟩, ⟨encodingHeadersMayBeGiven.watch⟩, ⟨createdResourceIsAtItsUri.watch⟩, ⟨scpRedirectionKeepsTheProducer.watch⟩, ⟨applicationErrorsHaveTheirStatus.watch⟩, ⟨causeMayNameTheRefusal.watch⟩]
  scenario := nrfCourseOfMessage 1 requesterFeaturesAreTold.respected ++ nrfCourseOfMessage 2 encodingHeadersMayBeGiven.respected ++ nrfCourseOfMessage 3 createdResourceIsAtItsUri.respected ++ nrfCourseOfMessage 4 scpRedirectionKeepsTheProducer.respected ++ nrfCourseOfMessage 5 applicationErrorsHaveTheirStatus.respected ++ nrfCourseOfMessage 6 causeMayNameTheRefusal.respected
  together := Or.inr (by decide +kernel)

def apiSecuritySubject : Subject where
  title := "5G NRF APIs: authorization and features of NFManagement"
  members := [⟨oauthMayAuthorizeTheApi.watch⟩, ⟨staticAuthorizationNeedsNoOAuth.watch⟩, ⟨tokenIsObtainedFirst.watch⟩, ⟨nfmScopesAreTheDefinedOnes.watch⟩, ⟨requiredNfmFeaturesAreSupported.watch⟩, ⟨optionalNfmFeaturesMayBeSupported.watch⟩, ⟨interPlmnFqdnNeedsTheFeature.watch⟩, ⟨dnnListIdsNeedTheFeature.watch⟩, ⟨sentProfilesMayReferToSharedData.watch⟩, ⟨sentProfilesNeedSharedDataRetrieval.watch⟩]
  scenario := nrfCourseOf 1 oauthMayAuthorizeTheApi.respected ++ nrfCourseOf 2 staticAuthorizationNeedsNoOAuth.respected ++ nrfCourseOf 3 tokenIsObtainedFirst.respected ++ nrfCourseOfMessage 4 nfmScopesAreTheDefinedOnes.respected ++ nrfCourseOf 5 requiredNfmFeaturesAreSupported.respected ++ nrfCourseOf 6 optionalNfmFeaturesMayBeSupported.respected ++ nrfCourseOfMessage 7 interPlmnFqdnNeedsTheFeature.respected ++ nrfCourseOfMessage 8 dnnListIdsNeedTheFeature.respected ++ nrfCourseOfMessage 9 sentProfilesMayReferToSharedData.respected ++ nrfCourseOfMessage 10 sentProfilesNeedSharedDataRetrieval.respected
  together := Or.inr (by decide +kernel)

def tokenRequestSubject : Subject where
  title := "5G NRF access tokens: the request"
  members := [⟨conditionalTokenParametersAreGiven.watch⟩, ⟨tokenParametersAreTrue.watch⟩, ⟨optionalTokenParametersMayBeGiven.watch⟩, ⟨tokenParametersStayInTheirCase.watch⟩, ⟨tokenParametersHaveTheirCardinality.watch⟩, ⟨routedRequestNamesTheProducerPlmn.watch⟩, ⟨routedTokenRequestGoesStraight.watch⟩, ⟨scopesHaveTheirForm.watch⟩, ⟨sameScopeMayBeLeftOut.watch⟩]
  scenario := nrfCourseOfMessage 1 conditionalTokenParametersAreGiven.respected ++ nrfCourseOfMessage 2 tokenParametersAreTrue.respected ++ nrfCourseOfMessage 3 optionalTokenParametersMayBeGiven.respected ++ nrfCourseOfMessage 4 tokenParametersStayInTheirCase.respected ++ nrfCourseOfMessage 5 tokenParametersHaveTheirCardinality.respected ++ nrfCourseOfMessage 6 routedRequestNamesTheProducerPlmn.respected ++ nrfCourseOf 7 routedTokenRequestGoesStraight.respected ++ nrfCourseOfMessage 8 scopesHaveTheirForm.respected ++ nrfCourseOfMessage 9 sameScopeMayBeLeftOut.respected
  together := Or.inr (by decide +kernel)

def tokenAnswerSubject : Subject where
  title := "5G NRF access tokens: answers and refusals"
  members := [⟨tokenAnswersAreNotCached.watch⟩, ⟨tokenErrorMayBeExplained.watch⟩, ⟨relaysGiveProblemDetailsForTheirErrors.watch⟩, ⟨refusedTokenNamesWhatIsMissing.watch⟩, ⟨unallowedRequesterGets403.watch⟩, ⟨unallowedRequesterShouldBeRefused.watch⟩]
  scenario := nrfCourseOfMessage 1 tokenAnswersAreNotCached.respected ++ nrfCourseOfMessage 2 tokenErrorMayBeExplained.respected ++ nrfCourseOfMessage 3 relaysGiveProblemDetailsForTheirErrors.respected ++ nrfCourseOfMessage 4 refusedTokenNamesWhatIsMissing.respected ++ nrfCourseOfMessage 5 unallowedRequesterGets403.respected ++ nrfCourseOfMessage 6 unallowedRequesterShouldBeRefused.respected
  together := Or.inr (by decide +kernel)

def tokenClaimsSubject : Subject where
  title := "5G NRF access tokens: claims"
  members := [⟨claimsAreTrue.watch⟩, ⟨conditionalClaimsAreGiven.watch⟩, ⟨optionalClaimsMayBeGiven.watch⟩, ⟨optionalClaimsStayInTheirCase.watch⟩, ⟨claimsHaveTheirCardinality.watch⟩, ⟨unknownClaimsAreIgnored.watch⟩, ⟨roamingNrfProvidesNetworkClaims.watch⟩]
  scenario := nrfCourseOfMessage 1 claimsAreTrue.respected ++ nrfCourseOfMessage 2 conditionalClaimsAreGiven.respected ++ nrfCourseOfMessage 3 optionalClaimsMayBeGiven.respected ++ nrfCourseOfMessage 4 optionalClaimsStayInTheirCase.respected ++ nrfCourseOfMessage 5 claimsHaveTheirCardinality.respected ++ nrfCourseOf 6 unknownClaimsAreIgnored.respected ++ nrfCourseOf 7 roamingNrfProvidesNetworkClaims.respected
  together := Or.inr (by decide +kernel)

def tokenKeysSubject : Subject where
  title := "5G NRF access tokens: endpoints, keys and identities"
  members := [⟨tokenEndpointsAreSupported.watch⟩, ⟨keyRequestNamesItsIssuer.watch⟩, ⟨multipartKeyIsWellFormed.watch⟩, ⟨keysHaveTheirEncoding.watch⟩, ⟨keyErrorsNameTheirCause.watch⟩, ⟨instanceIdsAreInLowerCase.watch⟩, ⟨instanceIdsAreReadWithoutCase.watch⟩]
  scenario := nrfCourseOf 1 tokenEndpointsAreSupported.respected ++ nrfCourseOfMessage 2 keyRequestNamesItsIssuer.respected ++ nrfCourseOfMessage 3 multipartKeyIsWellFormed.respected ++ nrfCourseOfMessage 4 keysHaveTheirEncoding.respected ++ nrfCourseOfMessage 5 keyErrorsNameTheirCause.respected ++ nrfCourseOfMessage 6 instanceIdsAreInLowerCase.respected ++ nrfCourseOf 7 instanceIdsAreReadWithoutCase.respected
  together := Or.inr (by decide +kernel)

def bootstrappingSubject : Subject where
  title := "5G NRF bootstrapping"
  members := [⟨bootstrapAnswerShouldBeCacheable.watch⟩, ⟨bootstrapCacheHasAnAge.watch⟩, ⟨bootstrapGetShouldBeConditional.watch⟩, ⟨bootstrapRedirectionTellsItsKind.watch⟩, ⟨bootstrapLinksNameTheResources.watch⟩, ⟨bootstrapAttributesHaveTheirType.watch⟩, ⟨bootstrapMayTellStatusAndFeatures.watch⟩, ⟨bootstrapFeaturesCoverEveryService.watch⟩, ⟨absentStatusMeansOperative.watch⟩, ⟨absentFeaturesAreNotNone.watch⟩]
  scenario := nrfCourseOfMessage 1 bootstrapAnswerShouldBeCacheable.respected ++ nrfCourseOfMessage 2 bootstrapCacheHasAnAge.respected ++ nrfCourseOfMessage 3 bootstrapGetShouldBeConditional.respected ++ nrfCourseOfMessage 4 bootstrapRedirectionTellsItsKind.respected ++ nrfCourseOfMessage 5 bootstrapLinksNameTheResources.respected ++ nrfCourseOfMessage 6 bootstrapAttributesHaveTheirType.respected ++ nrfCourseOfMessage 7 bootstrapMayTellStatusAndFeatures.respected ++ nrfCourseOfMessage 8 bootstrapFeaturesCoverEveryService.respected ++ nrfCourseOf 9 absentStatusMeansOperative.respected ++ nrfCourseOf 10 absentFeaturesAreNotNone.respected
  together := Or.inr (by decide +kernel)

/-- OAuth 2.0 is a choice of an NRF without static authorization; an NRF with it needs none. -/
theorem oauthMayAuthorizeTheApi_or_staticAuthorizationNeedsNoOAuth : Apart oauthMayAuthorizeTheApi staticAuthorizationNeedsNoOAuth := ⟨fun _ h k => notBoth k.2 h.2⟩

end FiveG.Nrf
