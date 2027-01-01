import FiveG.Ausf.Api
import FiveG.Ausf.Decisions

/-! The subjects of the services of the AUSF (29.509). Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Ausf
open FiveG.Sbi

def ausfTypesSubject : Subject where
  title := "5G AUSF: data types"
  members := [⟨authenticationRequestHasItsTypes.watch⟩, ⟨authenticationAnswerHasItsTypes.watch⟩, ⟨protectionRequestHasItsTypes.watch⟩, ⟨protectionAnswerHasItsTypes.watch⟩]
  scenario := ausfCourseOfMessage 1 authenticationRequestHasItsTypes.respected ++
    ausfCourseOfMessage 2 authenticationAnswerHasItsTypes.respected ++
    ausfCourseOfMessage 3 protectionRequestHasItsTypes.respected ++
    ausfCourseOfMessage 4 protectionAnswerHasItsTypes.respected
  together := Or.inr (by decide +kernel)

def authenticationStartSubject : Subject where
  title := "5G AUSF: start of an authentication"
  members := [⟨nswofGivesItsIndicator.watch⟩, ⟨servingNameHasTheSelectedPlmn.watch⟩, ⟨requestIndicatorsAreTrue.watch⟩, ⟨proseRequestNamesTheUe.watch⟩, ⟨createdContextIsLocated.watch⟩, ⟨contextLinksItsSubresource.watch⟩, ⟨authDataFitsTheMethod.watch⟩, ⟨methodIsTheOneOfTheUdm.watch⟩, ⟨firstPacketIsTheChallenge.watch⟩]
  scenario := ausfCourseOfMessage 1 nswofGivesItsIndicator.respected ++
    ausfCourseOfMessage 2 servingNameHasTheSelectedPlmn.respected ++
    ausfCourseOfMessage 3 requestIndicatorsAreTrue.respected ++
    ausfCourseOfMessage 4 proseRequestNamesTheUe.respected ++
    ausfCourseOfMessage 5 createdContextIsLocated.respected ++
    ausfCourseOfMessage 6 contextLinksItsSubresource.respected ++
    ausfCourseOfMessage 7 authDataFitsTheMethod.respected ++
    ausfCourseOfMessage 8 methodIsTheOneOfTheUdm.respected ++
    ausfCourseOfMessage 9 firstPacketIsTheChallenge.respected
  together := Or.inr (by decide +kernel)

def authenticationStepsSubject : Subject where
  title := "5G AUSF: confirmation and EAP session"
  members := [⟨consumerFollowsTheLink.watch⟩, ⟨confirmationCarriesTheResponse.watch⟩, ⟨eapPacketIsTheOneOfTheUe.watch⟩, ⟨notificationFollowsTheChallenge.watch⟩, ⟨sessionKeepsItsLink.watch⟩, ⟨sessionEndsWithAResult.watch⟩]
  scenario := ausfCourseOfMessage 1 consumerFollowsTheLink.respected ++
    ausfCourseOfMessage 2 confirmationCarriesTheResponse.respected ++
    ausfCourseOfMessage 3 eapPacketIsTheOneOfTheUe.respected ++
    ausfCourseOfMessage 4 notificationFollowsTheChallenge.respected ++
    ausfCourseOfMessage 5 sessionKeepsItsLink.respected ++
    ausfCourseOfMessage 6 sessionEndsWithAResult.respected
  together := Or.inr (by decide +kernel)

def authenticationResultsSubject : Subject where
  title := "5G AUSF: results and keys"
  members := [⟨resultMeansWhatItSays.watch⟩, ⟨successGivesTheKeys.watch⟩, ⟨noKseafForAnN5gcDevice.watch⟩, ⟨provisioningServersMayBeGiven.watch⟩, ⟨rgIndicationIsTrue.watch⟩]
  scenario := ausfCourseOfMessage 1 resultMeansWhatItSays.respected ++
    ausfCourseOfMessage 2 successGivesTheKeys.respected ++
    ausfCourseOfMessage 3 noKseafForAnN5gcDevice.respected ++
    ausfCourseOfMessage 4 provisioningServersMayBeGiven.respected ++
    ausfCourseOfMessage 5 rgIndicationIsTrue.respected
  together := Or.inr (by decide +kernel)

def protectionSubject : Subject where
  title := "5G AUSF: SoR and UPU protection"
  members := [⟨requestGoesToTheAusfOfTheUe.watch⟩, ⟨noContainerWithoutChange.watch⟩, ⟨transparentSteeringMayBeLeftOut.watch⟩, ⟨headerForTransparentContainers.watch⟩, ⟨transparentInfoMayBeSent.watch⟩, ⟨transparentInfoNeedsTheSupport.watch⟩, ⟨steeringListIsInPriorityOrder.watch⟩, ⟨expectedMacWhenAckAsked.watch⟩, ⟨updateCarriesWhatChanges.watch⟩, ⟨defaultNssaiIsSubscribed.watch⟩, ⟨defaultNssaiIsOfTheDefaults.watch⟩]
  scenario := ausfCourseOfMessage 1 requestGoesToTheAusfOfTheUe.respected ++
    ausfCourseOfMessage 2 noContainerWithoutChange.respected ++
    ausfCourseOfMessage 3 transparentSteeringMayBeLeftOut.respected ++
    ausfCourseOfMessage 4 headerForTransparentContainers.respected ++
    ausfCourseOfMessage 5 transparentInfoMayBeSent.respected ++
    ausfCourseOfMessage 6 transparentInfoNeedsTheSupport.respected ++
    ausfCourseOfMessage 7 steeringListIsInPriorityOrder.respected ++
    ausfCourseOfMessage 8 expectedMacWhenAckAsked.respected ++
    ausfCourseOfMessage 9 updateCarriesWhatChanges.respected ++
    ausfCourseOfMessage 10 defaultNssaiIsSubscribed.respected ++
    ausfCourseOfMessage 11 defaultNssaiIsOfTheDefaults.respected
  together := Or.inr (by decide +kernel)

def ausfApiSubject : Subject where
  title := "5G AUSF: URIs, bodies and features"
  members := [⟨requestsHaveTheirMethodAndUri.watch⟩, ⟨onlyTheDefinedOperations.watch⟩, ⟨ausfApiVersionIsV1.watch⟩, ⟨removalsHaveNoBody.watch⟩, ⟨ausfBodiesHaveTheirMediaType.watch⟩, ⟨ausfFeaturesAreTold.watch⟩, ⟨ausfScopesAreTheDefinedOnes.watch⟩, ⟨scpNamesTheNewAusf.watch⟩]
  scenario := ausfCourseOfMessage 1 requestsHaveTheirMethodAndUri.respected ++
    ausfCourseOfMessage 2 onlyTheDefinedOperations.respected ++
    ausfCourseOfMessage 3 ausfApiVersionIsV1.respected ++
    ausfCourseOfMessage 4 removalsHaveNoBody.respected ++
    ausfCourseOfMessage 5 ausfBodiesHaveTheirMediaType.respected ++
    ausfCourseOfMessage 6 ausfFeaturesAreTold.respected ++
    Nrf.nrfCourseOfMessage 7 ausfScopesAreTheDefinedOnes.respected ++
    courseOfMessage 8 scpNamesTheNewAusf.respected
  together := Or.inr (by decide +kernel)

def ausfStatusSubject : Subject where
  title := "5G AUSF: status codes and errors"
  members := [⟨ausfSuccessHasItsCode.watch⟩, ⟨ausfReasonHasItsCode.watch⟩, ⟨ausfCauseIsGiven.watch⟩, ⟨ausfCauseMayBeGiven.watch⟩, ⟨ausfErrorMeansWhatItSays.watch⟩, ⟨ausfCommonErrorsMayBeUsed.watch⟩, ⟨ausfFailureHasAListedCode.watch⟩]
  scenario := ausfCourseOfMessage 1 ausfSuccessHasItsCode.respected ++
    ausfCourseOfMessage 2 ausfReasonHasItsCode.respected ++
    ausfCourseOfMessage 3 ausfCauseIsGiven.respected ++
    ausfCourseOfMessage 4 ausfCauseMayBeGiven.respected ++
    ausfCourseOfMessage 5 ausfErrorMeansWhatItSays.respected ++
    ausfCourseOfMessage 6 ausfCommonErrorsMayBeUsed.respected ++
    ausfCourseOfMessage 7 ausfFailureHasAListedCode.respected
  together := Or.inr (by decide +kernel)

def ausfRedirectionSubject : Subject where
  title := "5G AUSF: redirections"
  members := [⟨ausfRedirectionMayBeUsed.watch⟩, ⟨ausfRedirectionGivesAnotherUri.watch⟩, ⟨newAusfIsNamed.watch⟩, ⟨ausfTargetMayBeNamed.watch⟩, ⟨scpMayRedirectAusfRequests.watch⟩]
  scenario := ausfCourseOfMessage 1 ausfRedirectionMayBeUsed.respected ++
    ausfCourseOfMessage 2 ausfRedirectionGivesAnotherUri.respected ++
    ausfCourseOfMessage 3 newAusfIsNamed.respected ++
    ausfCourseOfMessage 4 ausfTargetMayBeNamed.respected ++
    ausfCourseOfMessage 5 scpMayRedirectAusfRequests.respected
  together := Or.inr (by decide +kernel)

def ausfServicesSubject : Subject where
  title := "5G AUSF: services and authentication decisions"
  members := [⟨ausfOffersItsServices.watch⟩, ⟨ausfServesSnpnScenarios.watch⟩, ⟨ausfOperationsServeTheirPurpose.watch⟩, ⟨ausfRetrievesWhatItNeeds.watch⟩, ⟨fnRgIsNotAuthenticated.watch⟩, ⟨subresourceIsCreated.watch⟩, ⟨oneSubresourcePerUe.watch⟩, ⟨subresourceIsNotKept.watch⟩, ⟨amfRemovesTheResult.watch⟩, ⟨ausfRemovesTheResultAtTheUdm.watch⟩, ⟨staleContextIsCleared.watch⟩, ⟨contextMayBeClearedAfterDeregistration.watch⟩, ⟨latestKausfIsNotCleared.watch⟩, ⟨otherEapMethodsMayBeUsed.watch⟩, ⟨eapMethodsNeedTheirAnnex.watch⟩]
  scenario := ausfCourseOf 1 ausfOffersItsServices.respected ++
    ausfCourseOf 2 ausfServesSnpnScenarios.respected ++
    ausfCourseOf 3 ausfOperationsServeTheirPurpose.respected ++
    ausfCourseOf 4 ausfRetrievesWhatItNeeds.respected ++
    ausfCourseOf 5 fnRgIsNotAuthenticated.respected ++
    ausfCourseOf 6 subresourceIsCreated.respected ++
    ausfCourseOf 7 oneSubresourcePerUe.respected ++
    ausfCourseOf 8 subresourceIsNotKept.respected ++
    ausfCourseOf 9 amfRemovesTheResult.respected ++
    ausfCourseOf 10 ausfRemovesTheResultAtTheUdm.respected ++
    ausfCourseOf 11 staleContextIsCleared.respected ++
    ausfCourseOf 12 contextMayBeClearedAfterDeregistration.respected ++
    ausfCourseOf 13 latestKausfIsNotCleared.respected ++
    ausfCourseOf 14 otherEapMethodsMayBeUsed.respected ++
    ausfCourseOf 15 eapMethodsNeedTheirAnnex.respected
  together := Or.inr (by decide +kernel)

def ausfProtectionDecisionsSubject : Subject where
  title := "5G AUSF: protection decisions and common clauses"
  members := [⟨sorHeaderIsUsed.watch⟩, ⟨protectionWaitsForANewKausf.watch⟩, ⟨routingIdGoesThroughNspaf.watch⟩, ⟨transparentInfoReplacesTheList.watch⟩, ⟨absentTechnologiesAreAllPreferred.watch⟩, ⟨unsupportedSchemeIsNotCached.watch⟩, ⟨ausfCommonClausesAreFollowed.watch⟩, ⟨ausfContentTypesAreSupported.watch⟩, ⟨ausfTokenIsObtainedFirst.watch⟩, ⟨ausfAccessMayUseOauth.watch⟩, ⟨ausfExtendedRedirectionIsSupported.watch⟩, ⟨transparentFeaturesAreOptional.watch⟩, ⟨ausfFeatureIsCarriedOut.watch⟩, ⟨ausfOldRedirectionWithoutTheFeature.watch⟩]
  scenario := ausfCourseOf 1 sorHeaderIsUsed.respected ++
    ausfCourseOf 2 protectionWaitsForANewKausf.respected ++
    ausfCourseOf 3 routingIdGoesThroughNspaf.respected ++
    ausfCourseOf 4 transparentInfoReplacesTheList.respected ++
    ausfCourseOf 5 absentTechnologiesAreAllPreferred.respected ++
    ausfCourseOf 6 unsupportedSchemeIsNotCached.respected ++
    ausfCourseOf 7 ausfCommonClausesAreFollowed.respected ++
    ausfCourseOf 8 ausfContentTypesAreSupported.respected ++
    ausfCourseOf 9 ausfTokenIsObtainedFirst.respected ++
    ausfCourseOf 10 ausfAccessMayUseOauth.respected ++
    ausfCourseOf 11 ausfExtendedRedirectionIsSupported.respected ++
    ausfCourseOf 12 transparentFeaturesAreOptional.respected ++
    ausfCourseOf 13 ausfFeatureIsCarriedOut.respected ++
    ausfCourseOf 14 ausfOldRedirectionWithoutTheFeature.respected
  together := Or.inr (by decide +kernel)

end FiveG.Ausf
