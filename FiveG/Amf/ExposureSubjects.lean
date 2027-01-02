import FiveG.Amf.ExposureFeatures
import FiveG.Amf.ExposureApi
import FiveG.Amf.ExposureErrors
import FiveG.Amf.ExposureTransport

/-! The subjects of the rules on the use of the APIs of the services of the AMF beside its communication service. Each subject has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Amf
open FiveG.Sbi

def otherServicesFeaturesSubject : Subject where
  title := "5G AMF other services: features"
  members := [⟨mandatoryNamfFeaturesAreSupported.watch⟩, ⟨otherNamfFeaturesAreOptional.watch⟩, ⟨supportedNamfFeatureIsCarriedOut.watch⟩]
  scenario := courseOfAmfDeed 1 mandatoryNamfFeaturesAreSupported.respected ++ courseOfAmfDeed 2 otherNamfFeaturesAreOptional.respected ++ courseOfAmfDeed 3 supportedNamfFeatureIsCarriedOut.respected
  together := Or.inr (by decide +kernel)

def otherServicesNegotiationOfFeaturesSubject : Subject where
  title := "5G AMF other services: negotiation of features"
  members := [⟨namfConsumerTellsItsFeatures.watch⟩, ⟨amfAnswersWithTheNamfFeatures.watch⟩, ⟨namfFeatureMaskIsTrue.watch⟩, ⟨namfNegotiationFollowsItsClause.watch⟩,
    ⟨namfAttributesNeedTheirFeature.watch⟩]
  scenario := courseOfAmfMessage 1 namfConsumerTellsItsFeatures.respected ++ courseOfAmfMessage 2 amfAnswersWithTheNamfFeatures.respected ++
    SmPolicy.courseOfPolicyValue 3 namfFeatureMaskIsTrue.respected ++ courseOfAmfDeed 4 namfNegotiationFollowsItsClause.respected ++
    SmPolicy.courseOfPolicyValue 5 namfAttributesNeedTheirFeature.respected
  together := Or.inr (by decide +kernel)

def otherServicesOperationsAndURIsSubject : Subject where
  title := "5G AMF other services: operations and URIs"
  members := [⟨namfOperationsServeTheirPurpose.watch⟩, ⟨namfOperationsHaveTheirMethodAndUri.watch⟩, ⟨eventNotificationGoesToItsUri.watch⟩, ⟨namfResourcesHaveOnlyTheirOperations.watch⟩,
    ⟨namfApisHaveTheirVersion.watch⟩, ⟨mostNamfRequestsHaveNoQuery.watch⟩, ⟨createdNamfResourceIsAddressedByItsUri.watch⟩, ⟨namfResourcesFollowTheirArchetype.watch⟩]
  scenario := courseOfAmfMessage 1 namfOperationsServeTheirPurpose.respected ++ courseOfAmfMessage 2 namfOperationsHaveTheirMethodAndUri.respected ++
    courseOfAmfMessage 3 eventNotificationGoesToItsUri.respected ++ courseOfAmfMessage 4 namfResourcesHaveOnlyTheirOperations.respected ++ courseOfAmfMessage 5 namfApisHaveTheirVersion.respected ++
    courseOfAmfMessage 6 mostNamfRequestsHaveNoQuery.respected ++ courseOfAmfMessage 7 createdNamfResourceIsAddressedByItsUri.respected ++ courseOfAmfDeed 8 namfResourcesFollowTheirArchetype.respected
  together := Or.inr (by decide +kernel)

def otherServicesUEAndQueryOfARequestSubject : Subject where
  title := "5G AMF other services: UE and query of a request"
  members := [⟨reachableUeIsNamedByItsSupi.watch⟩, ⟨locatedUeIsNamedByItsSupiOrPei.watch⟩, ⟨positionedUeIsNamedByItsSupiOrPei.watch⟩, ⟨positionedUeMayBeNamedByItsGpsi.watch⟩,
    ⟨informationIsAskedByItsClass.watch⟩, ⟨conditionalParametersAreGiven.watch⟩, ⟨parametersOfTheInformationHaveTheirType.watch⟩, ⟨reachabilityIsAskedAsReachable.watch⟩]
  scenario := courseOfAmfMessage 1 reachableUeIsNamedByItsSupi.respected ++ courseOfAmfMessage 2 locatedUeIsNamedByItsSupiOrPei.respected ++
    courseOfAmfMessage 3 positionedUeIsNamedByItsSupiOrPei.respected ++ courseOfAmfMessage 4 positionedUeMayBeNamedByItsGpsi.respected ++
    courseOfAmfMessage 5 informationIsAskedByItsClass.respected ++ courseOfAmfMessage 6 conditionalParametersAreGiven.respected ++
    courseOfAmfMessage 7 parametersOfTheInformationHaveTheirType.respected ++ courseOfAmfMessage 8 reachabilityIsAskedAsReachable.respected
  together := Or.inr (by decide +kernel)

def otherServicesBodiesAndSuccessSubject : Subject where
  title := "5G AMF other services: bodies and success"
  members := [⟨namfMessagesHaveTheirBody.watch⟩, ⟨someNamfMessagesHaveNoBody.watch⟩, ⟨namfSuccessHasItsCode.watch⟩, ⟨answerHasContentWhenThereIsSome.watch⟩, ⟨createdNamfResourceIsAtItsUri.watch⟩,
    ⟨owedNotificationIsSent.watch⟩]
  scenario := courseOfAmfMessage 1 namfMessagesHaveTheirBody.respected ++ courseOfAmfMessage 2 someNamfMessagesHaveNoBody.respected ++ courseOfAmfMessage 3 namfSuccessHasItsCode.respected ++
    courseOfAmfMessage 4 answerHasContentWhenThereIsSome.respected ++ courseOfAmfMessage 5 createdNamfResourceIsAtItsUri.respected ++ courseOfAmfDeed 6 owedNotificationIsSent.respected
  together := Or.inr (by decide +kernel)

def otherServicesRedirectionSubject : Subject where
  title := "5G AMF other services: redirection"
  members := [⟨namfRequestsMayBeRedirected.watch⟩, ⟨namfRedirectionGivesAnotherUri.watch⟩, ⟨namfRedirectionStaysInTheSet.watch⟩, ⟨newNamfTargetMayBeNamed.watch⟩, ⟨newNamfTargetIsTrue.watch⟩,
    ⟨otherNamfTargetOfTheSetIsNamed.watch⟩, ⟨namfRedirectionMayHaveABody.watch⟩, ⟨bodyOfANamfRedirectionHasItsType.watch⟩, ⟨maintenanceRedirectsTheInformationOnce.watch⟩,
    ⟨maintenanceMayRedirectReachabilityOnce.watch⟩, ⟨scpNamesTheAmfOfAnotherService.watch⟩]
  scenario := courseOfAmfMessage 1 namfRequestsMayBeRedirected.respected ++ courseOfAmfMessage 2 namfRedirectionGivesAnotherUri.respected ++
    courseOfAmfMessage 3 namfRedirectionStaysInTheSet.respected ++ courseOfAmfMessage 4 newNamfTargetMayBeNamed.respected ++ courseOfAmfMessage 5 newNamfTargetIsTrue.respected ++
    courseOfAmfMessage 6 otherNamfTargetOfTheSetIsNamed.respected ++ courseOfAmfMessage 7 namfRedirectionMayHaveABody.respected ++ courseOfAmfMessage 8 bodyOfANamfRedirectionHasItsType.respected ++
    courseOfAmfMessage 9 maintenanceRedirectsTheInformationOnce.respected ++ courseOfAmfMessage 10 maintenanceMayRedirectReachabilityOnce.respected ++
    courseOfAmfDeed 11 scpNamesTheAmfOfAnotherService.respected
  together := Or.inr (by decide +kernel)

def otherServicesFailuresSubject : Subject where
  title := "5G AMF other services: failures"
  members := [⟨namfFailureHasAListedCode.watch⟩, ⟨mandatoryNamfErrorCodesApply.watch⟩, ⟨namfReasonHasItsCode.watch⟩, ⟨namfCauseIsGiven.watch⟩, ⟨namfCauseMayBeGiven.watch⟩,
    ⟨namfErrorMeansWhatItSays.watch⟩, ⟨commonErrorsMayServeEveryNamfService.watch⟩, ⟨unavailableAmfGivesNoRetryTime.watch⟩, ⟨namfErrorsHaveTheirType.watch⟩, ⟨handoverToEpsNamesTheMme.watch⟩,
    ⟨handoverToEpsMayTellTheLocation.watch⟩]
  scenario := courseOfAmfMessage 1 namfFailureHasAListedCode.respected ++ courseOfAmfDeed 2 mandatoryNamfErrorCodesApply.respected ++ courseOfAmfMessage 3 namfReasonHasItsCode.respected ++
    courseOfAmfMessage 4 namfCauseIsGiven.respected ++ courseOfAmfMessage 5 namfCauseMayBeGiven.respected ++ courseOfAmfMessage 6 namfErrorMeansWhatItSays.respected ++
    courseOfAmfMessage 7 commonErrorsMayServeEveryNamfService.respected ++ courseOfAmfMessage 8 unavailableAmfGivesNoRetryTime.respected ++ courseOfAmfMessage 9 namfErrorsHaveTheirType.respected ++
    courseOfAmfMessage 10 handoverToEpsNamesTheMme.respected ++ courseOfAmfMessage 11 handoverToEpsMayTellTheLocation.respected
  together := Or.inr (by decide +kernel)

def otherServicesBodiesAndHeadersSubject : Subject where
  title := "5G AMF other services: bodies and headers"
  members := [⟨namfBodiesHaveTheirMediaType.watch⟩, ⟨mbsMultipartIsWellFormed.watch⟩, ⟨mbsBinaryDataComeInTheirPart.watch⟩, ⟨mbsRootNeedsNoStartParameter.watch⟩, ⟨mbsBinaryPartsAreNgap.watch⟩,
    ⟨namfContentTypesAreSupported.watch⟩, ⟨mbsMultipartIsSupportedWhereNeeded.watch⟩, ⟨mbsBinaryPartHasItsElement.watch⟩, ⟨n2InformationMayBeThese.watch⟩,
    ⟨releaseResponseGoesOnlyAfterARequiredRelease.watch⟩, ⟨noCustomHeaderOfTheNamfServices.watch⟩]
  scenario := courseOfAmfMessage 1 namfBodiesHaveTheirMediaType.respected ++ courseOfAmfMessage 2 mbsMultipartIsWellFormed.respected ++ courseOfAmfMessage 3 mbsBinaryDataComeInTheirPart.respected ++
    courseOfAmfMessage 4 mbsRootNeedsNoStartParameter.respected ++ courseOfAmfMessage 5 mbsBinaryPartsAreNgap.respected ++ courseOfAmfDeed 6 namfContentTypesAreSupported.respected ++
    courseOfAmfDeed 7 mbsMultipartIsSupportedWhereNeeded.respected ++ courseOfAmfDeed 8 mbsBinaryPartHasItsElement.respected ++ courseOfAmfDeed 9 n2InformationMayBeThese.respected ++
    courseOfAmfDeed 10 releaseResponseGoesOnlyAfterARequiredRelease.respected ++ courseOfAmfMessage 11 noCustomHeaderOfTheNamfServices.respected
  together := Or.inr (by decide +kernel)

def otherServicesUseOfTheAPIsSubject : Subject where
  title := "5G AMF other services: use of the APIs"
  members := [⟨namfApisFollowTheCommonClauses.watch⟩, ⟨namfServicesUseTheirApi.watch⟩, ⟨namfDataStructuresAreSupported.watch⟩, ⟨reusedNamfTypesComeFromTheirSpecification.watch⟩,
    ⟨namfVariablesAreSupported.watch⟩]
  scenario := courseOfAmfDeed 1 namfApisFollowTheCommonClauses.respected ++ courseOfAmfDeed 2 namfServicesUseTheirApi.respected ++ courseOfAmfDeed 3 namfDataStructuresAreSupported.respected ++
    courseOfAmfDeed 4 reusedNamfTypesComeFromTheirSpecification.respected ++ courseOfAmfDeed 5 namfVariablesAreSupported.respected
  together := Or.inr (by decide +kernel)

def otherServicesSecuritySubject : Subject where
  title := "5G AMF other services: security"
  members := [⟨namfAccessMayBeAuthorized.watch⟩, ⟨namfOauthIsUsedAsSaid.watch⟩, ⟨namfTokenIsObtainedFirst.watch⟩, ⟨namfScopesAreTheDefinedOnes.watch⟩, ⟨namfScopeGivesItsOperations.watch⟩,
    ⟨namfScopeGivesNothingElse.watch⟩]
  scenario := courseOfAmfDeed 1 namfAccessMayBeAuthorized.respected ++ courseOfAmfDeed 2 namfOauthIsUsedAsSaid.respected ++ courseOfAmfDeed 3 namfTokenIsObtainedFirst.respected ++
    Nrf.nrfCourseOfMessage 4 namfScopesAreTheDefinedOnes.respected ++ courseOfAmfDeed 5 namfScopeGivesItsOperations.respected ++ courseOfAmfDeed 6 namfScopeGivesNothingElse.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
