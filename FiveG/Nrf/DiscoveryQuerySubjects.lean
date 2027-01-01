import FiveG.Nrf.DiscoveryParameters
import FiveG.Nrf.DiscoverySelection
import FiveG.Nrf.DiscoveryAnswers
import FiveG.Nrf.SeppAndBootstrap

/-! The subjects of the query parameters of a discovery (29.510 6.2.3.2.3.1). Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Nrf
open FiveG.Sbi

def queryOfADiscoverySubject : Subject where
  title := "5G NRF: query of a discovery"
  members := [⟨discoveryNamesBothTypes.watch⟩, ⟨requesterTellsWhoItIs.watch⟩, ⟨discoveryParametersHaveTheirForm.watch⟩, ⟨namedServicesAreDistinct.watch⟩, ⟨localityRanksAreCounted.watch⟩, ⟨discoveryParametersAreTrue.watch⟩,
    ⟨discoveryParametersSuitTheTarget.watch⟩, ⟨discoveryParametersHaveTheirCompanions.watch⟩, ⟨targetParametersMayBeGiven.watch⟩, ⟨companionsHaveTheRightContent.watch⟩, ⟨unneededFeaturesAreZero.watch⟩]
  scenario := nrfCourseOfMessage 1 discoveryNamesBothTypes.respected ++ nrfCourseOfMessage 2 requesterTellsWhoItIs.respected ++ nrfCourseOfMessage 3 discoveryParametersHaveTheirForm.respected ++
    nrfCourseOfMessage 4 namedServicesAreDistinct.respected ++ nrfCourseOfMessage 5 localityRanksAreCounted.respected ++ nrfCourseOfMessage 6 discoveryParametersAreTrue.respected ++
    nrfCourseOfMessage 7 discoveryParametersSuitTheTarget.respected ++ nrfCourseOfMessage 8 discoveryParametersHaveTheirCompanions.respected ++ nrfCourseOfMessage 9 targetParametersMayBeGiven.respected ++
    nrfCourseOfMessage 10 companionsHaveTheRightContent.respected ++ nrfCourseOfMessage 11 unneededFeaturesAreZero.respected
  together := Or.inr (by decide +kernel)

def contentOfAQuerySubject : Subject where
  title := "5G NRF: parameters of a query that depend on each other or on the networks"
  members := [⟨precedenceOrdersThePreferences.watch⟩, ⟨someParametersExcludeEachOther.watch⟩, ⟨featureIsRequiredOrPreferred.watch⟩, ⟨someParametersAreForIntermediaries.watch⟩, ⟨intermediaryMayAskForMore.watch⟩,
    ⟨otherPlmnIsNamed.watch⟩, ⟨ownNetworkMayBeNamed.watch⟩, ⟨targetPlmnMayBeLeftOutBetweenNrfs.watch⟩, ⟨wantedPlmnIsNamed.watch⟩, ⟨snpnRequesterIsNamed.watch⟩, ⟨snpnTargetIsNamed.watch⟩,
    ⟨homeNrfUriIsPassedOn.watch⟩]
  scenario := nrfCourseOfMessage 1 precedenceOrdersThePreferences.respected ++ nrfCourseOfMessage 2 someParametersExcludeEachOther.respected ++ nrfCourseOfMessage 3 featureIsRequiredOrPreferred.respected ++
    nrfCourseOfMessage 4 someParametersAreForIntermediaries.respected ++ nrfCourseOfMessage 5 intermediaryMayAskForMore.respected ++ nrfCourseOfMessage 6 otherPlmnIsNamed.respected ++
    nrfCourseOfMessage 7 ownNetworkMayBeNamed.respected ++ nrfCourseOfMessage 8 targetPlmnMayBeLeftOutBetweenNrfs.respected ++ nrfCourseOfMessage 9 wantedPlmnIsNamed.respected ++
    nrfCourseOfMessage 10 snpnRequesterIsNamed.respected ++ nrfCourseOfMessage 11 snpnTargetIsNamed.respected ++ nrfCourseOfMessage 12 homeNrfUriIsPassedOn.respected
  together := Or.inr (by decide +kernel)

def conditionsOfAQuerySubject : Subject where
  title := "5G NRF: conditions of the query parameters"
  members := [⟨ausfAndUdmAreFoundByUser.watch⟩, ⟨discoveryFeaturesAreTold.watch⟩, ⟨otherFeaturesMayBeTold.watch⟩, ⟨holderOfTheProfileIsNamed.watch⟩, ⟨pfcpFeatureHasItsParameter.watch⟩, ⟨visitedSmfNeedsOtherCriteria.watch⟩,
    ⟨targetPlmnIsInTheDnn.watch⟩, ⟨requesterSlicesAreThoseOfTheTarget.watch⟩, ⟨requesterDomainStaysInThePlmn.watch⟩, ⟨homeKeyIsForTheOwnPlmn.watch⟩, ⟨centralNsacfIsForTheWholePlmn.watch⟩,
    ⟨pcscfByUserNeedsTheFeature.watch⟩]
  scenario := nrfCourseOfMessage 1 ausfAndUdmAreFoundByUser.respected ++ nrfCourseOfMessage 2 discoveryFeaturesAreTold.respected ++ nrfCourseOfMessage 3 otherFeaturesMayBeTold.respected ++
    nrfCourseOfMessage 4 holderOfTheProfileIsNamed.respected ++ nrfCourseOfMessage 5 pfcpFeatureHasItsParameter.respected ++ nrfCourseOfMessage 6 visitedSmfNeedsOtherCriteria.respected ++
    nrfCourseOfMessage 7 targetPlmnIsInTheDnn.respected ++ nrfCourseOfMessage 8 requesterSlicesAreThoseOfTheTarget.respected ++ nrfCourseOfMessage 9 requesterDomainStaysInThePlmn.respected ++
    nrfCourseOfMessage 10 homeKeyIsForTheOwnPlmn.respected ++ nrfCourseOfMessage 11 centralNsacfIsForTheWholePlmn.respected ++ nrfCourseOfMessage 12 pcscfByUserNeedsTheFeature.respected
  together := Or.inr (by decide +kernel)

def usesOfAQuerySubject : Subject where
  title := "5G NRF: uses of the query parameters"
  members := [⟨sharingValuesAreConfigured.watch⟩, ⟨notesLetParametersBeUsed.watch⟩, ⟨localityMayComeFromTheUpf.watch⟩, ⟨sharedSmfMayBeFoundByPlace.watch⟩, ⟨packetInspectionShouldBePreferred.watch⟩,
    ⟨intermediateSmfIsInserted.watch⟩, ⟨discoveryRequestHasNoBody.watch⟩, ⟨discoveryRequestMayHaveHeaders.watch⟩, ⟨seppHasNoOtherServices.watch⟩, ⟨oauth2RequirementIsTrue.watch⟩]
  scenario := nrfCourseOfMessage 1 sharingValuesAreConfigured.respected ++ nrfCourseOfMessage 2 notesLetParametersBeUsed.respected ++ nrfCourseOfMessage 3 localityMayComeFromTheUpf.respected ++
    nrfCourseOfMessage 4 sharedSmfMayBeFoundByPlace.respected ++ nrfCourseOfMessage 5 packetInspectionShouldBePreferred.respected ++ nrfCourseOfMessage 6 intermediateSmfIsInserted.respected ++
    nrfCourseOfMessage 7 discoveryRequestHasNoBody.respected ++ nrfCourseOfMessage 8 discoveryRequestMayHaveHeaders.respected ++ nrfCourseOfMessage 9 seppHasNoOtherServices.respected ++
    nrfCourseOfMessage 10 oauth2RequirementIsTrue.respected
  together := Or.inr (by decide +kernel)

def profilesFoundSubject : Subject where
  title := "5G NRF: profiles that a discovery finds"
  members := [⟨returnedProfilesMatchTheQuery.watch⟩, ⟨matchingProfilesAreFound.watch⟩, ⟨ignoredParametersExcludeNothing.watch⟩, ⟨unsupportedParameterIsNoError.watch⟩, ⟨onlyTheFirstPlmnCounts.watch⟩,
    ⟨everyListedInstanceIsReturned.watch⟩, ⟨onlyAdmittedRequestersFindAnNf.watch⟩, ⟨silentRequesterFindsOpenNfs.watch⟩, ⟨onlyNamedServicesAreReturned.watch⟩, ⟨everyNamedServiceIsReturned.watch⟩,
    ⟨returnedSlicesAreThoseAskedFor.watch⟩]
  scenario := nrfCourseOfMessage 1 returnedProfilesMatchTheQuery.respected ++ nrfCourseOfMessage 2 matchingProfilesAreFound.respected ++ nrfCourseOfMessage 3 ignoredParametersExcludeNothing.respected ++
    nrfCourseOfMessage 4 unsupportedParameterIsNoError.respected ++ nrfCourseOfMessage 5 onlyTheFirstPlmnCounts.respected ++ nrfCourseOfMessage 6 everyListedInstanceIsReturned.respected ++
    nrfCourseOfMessage 7 onlyAdmittedRequestersFindAnNf.respected ++ nrfCourseOfMessage 8 silentRequesterFindsOpenNfs.respected ++ nrfCourseOfMessage 9 onlyNamedServicesAreReturned.respected ++
    nrfCourseOfMessage 10 everyNamedServiceIsReturned.respected ++ nrfCourseOfMessage 11 returnedSlicesAreThoseAskedFor.respected
  together := Or.inr (by decide +kernel)

def contentOfFoundProfilesSubject : Subject where
  title := "5G NRF: content of the profiles found"
  members := [⟨returnedPlmnSlicesAreThoseAskedFor.watch⟩, ⟨typeInformationKeepsAllSlices.watch⟩, ⟨allDefaultSubscriptionsAreReturned.watch⟩, ⟨allVendorFeaturesAreReturned.watch⟩, ⟨backupAmfsReplaceAnAmf.watch⟩,
    ⟨mbSmfOfTheSessionIsReturned.watch⟩, ⟨vflClientsTogetherHaveTheFeatures.watch⟩, ⟨roamingProducersAreInOrder.watch⟩, ⟨ownSnpnServesAnExternalHolder.watch⟩, ⟨excludedInstancesAreLeftOut.watch⟩]
  scenario := nrfCourseOfMessage 1 returnedPlmnSlicesAreThoseAskedFor.respected ++ nrfCourseOfMessage 2 typeInformationKeepsAllSlices.respected ++ nrfCourseOfMessage 3 allDefaultSubscriptionsAreReturned.respected ++
    nrfCourseOfMessage 4 allVendorFeaturesAreReturned.respected ++ nrfCourseOfMessage 5 backupAmfsReplaceAnAmf.respected ++ nrfCourseOfMessage 6 mbSmfOfTheSessionIsReturned.respected ++
    nrfCourseOfMessage 7 vflClientsTogetherHaveTheFeatures.respected ++ nrfCourseOfMessage 8 roamingProducersAreInOrder.respected ++ nrfCourseOfMessage 9 ownSnpnServesAnExternalHolder.respected ++
    nrfCourseOfMessage 10 excludedInstancesAreLeftOut.respected
  together := Or.inr (by decide +kernel)

def setsAndAreasFoundSubject : Subject where
  title := "5G NRF: service sets and areas in a discovery"
  members := [⟨serviceSetIsReturned.watch⟩, ⟨equivalentServiceSetsAreAdded.watch⟩, ⟨partOfTheTaisMayBeServed.watch⟩, ⟨asManyTaisAsPossibleAreServed.watch⟩, ⟨unservedTaisAreListed.watch⟩, ⟨silentUpfsMayBeReturned.watch⟩]
  scenario := nrfCourseOfMessage 1 serviceSetIsReturned.respected ++ nrfCourseOfMessage 2 equivalentServiceSetsAreAdded.respected ++ nrfCourseOfMessage 3 partOfTheTaisMayBeServed.respected ++
    nrfCourseOfMessage 4 asManyTaisAsPossibleAreServed.respected ++ nrfCourseOfMessage 5 unservedTaisAreListed.respected ++ nrfCourseOfMessage 6 silentUpfsMayBeReturned.respected
  together := Or.inr (by decide +kernel)

def preferencesOfADiscoverySubject : Subject where
  title := "5G NRF: preferences of a discovery"
  members := [⟨firstChoicesComeFirst.watch⟩, ⟨preferredProfilesAreReturned.watch⟩, ⟨vendorFeaturesArePreferred.watch⟩, ⟨bestLocalityIsPreferred.watch⟩, ⟨otherLocalitiesHaveLowerPriority.watch⟩,
    ⟨prioritiesMayFollowTheLocality.watch⟩, ⟨precedenceOfPreferencesIsUsed.watch⟩, ⟨precedenceGivesThePriority.watch⟩, ⟨otherProfilesMayBeReturned.watch⟩, ⟨otherClientTypesMayBeServed.watch⟩]
  scenario := nrfCourseOfMessage 1 firstChoicesComeFirst.respected ++ nrfCourseOfMessage 2 preferredProfilesAreReturned.respected ++ nrfCourseOfMessage 3 vendorFeaturesArePreferred.respected ++
    nrfCourseOfMessage 4 bestLocalityIsPreferred.respected ++ nrfCourseOfMessage 5 otherLocalitiesHaveLowerPriority.respected ++ nrfCourseOfMessage 6 prioritiesMayFollowTheLocality.respected ++
    nrfCourseOfMessage 7 precedenceOfPreferencesIsUsed.respected ++ nrfCourseOfMessage 8 precedenceGivesThePriority.respected ++ nrfCourseOfMessage 9 otherProfilesMayBeReturned.respected ++
    nrfCourseOfMessage 10 otherClientTypesMayBeServed.respected
  together := Or.inr (by decide +kernel)

def extentOfAResultSubject : Subject where
  title := "5G NRF: complex queries and size of a discovery result"
  members := [⟨complexQueryRelatesTheParameters.watch⟩, ⟨complexQueryMayBeSupported.watch⟩, ⟨unsupportedComplexQueryIsRejected.watch⟩, ⟨limitIsKept.watch⟩, ⟨payloadStaysWithinTheLimit.watch⟩,
    ⟨completeResultIsReturned.watch⟩, ⟨completeResultMayBeStoredOrShortened.watch⟩, ⟨partnerNrfMayGetTheDiscovery.watch⟩, ⟨targetPlmnIsResolved.watch⟩]
  scenario := nrfCourseOfMessage 1 complexQueryRelatesTheParameters.respected ++ nrfCourseOfMessage 2 complexQueryMayBeSupported.respected ++ nrfCourseOfMessage 3 unsupportedComplexQueryIsRejected.respected ++
    nrfCourseOfMessage 4 limitIsKept.respected ++ nrfCourseOfMessage 5 payloadStaysWithinTheLimit.respected ++ nrfCourseOfMessage 6 completeResultIsReturned.respected ++
    nrfCourseOfMessage 7 completeResultMayBeStoredOrShortened.respected ++ nrfCourseOfMessage 8 partnerNrfMayGetTheDiscovery.respected ++ nrfCourseOfMessage 9 targetPlmnIsResolved.respected
  together := Or.inr (by decide +kernel)

def answersToADiscoverySubject : Subject where
  title := "5G NRF: answers to a discovery"
  members := [⟨discoveryResultIsASearchResult.watch⟩, ⟨missingParameterIsNamed.watch⟩, ⟨silentRequesterMayBeRejected.watch⟩, ⟨falseRequesterIsAnInvalidClient.watch⟩, ⟨forbiddenDiscoveryGets403.watch⟩,
    ⟨unknownSearchGets404.watch⟩, ⟨unroutableDiscoveryMayGet404.watch⟩, ⟨discoveryErrorsGiveTheReason.watch⟩, ⟨redirectionNamesTheResource.watch⟩, ⟨discoveryResultMayBeRedirected.watch⟩,
    ⟨discoveryHeadersAreUsable.watch⟩, ⟨discoveryResultMayBeEncoded.watch⟩]
  scenario := nrfCourseOfMessage 1 discoveryResultIsASearchResult.respected ++ nrfCourseOfMessage 2 missingParameterIsNamed.respected ++ nrfCourseOfMessage 3 silentRequesterMayBeRejected.respected ++
    nrfCourseOfMessage 4 falseRequesterIsAnInvalidClient.respected ++ nrfCourseOfMessage 5 forbiddenDiscoveryGets403.respected ++ nrfCourseOfMessage 6 unknownSearchGets404.respected ++
    nrfCourseOfMessage 7 unroutableDiscoveryMayGet404.respected ++ nrfCourseOfMessage 8 discoveryErrorsGiveTheReason.respected ++ nrfCourseOfMessage 9 redirectionNamesTheResource.respected ++
    nrfCourseOfMessage 10 discoveryResultMayBeRedirected.respected ++ nrfCourseOfMessage 11 discoveryHeadersAreUsable.respected ++ nrfCourseOfMessage 12 discoveryResultMayBeEncoded.respected
  together := Or.inr (by decide +kernel)

end FiveG.Nrf
