import FiveG.Nrf.Management
import FiveG.Nrf.Discovery
import FiveG.Nrf.Canary

/-! The subjects of the NRF services (29.510 clause 5 and annex D): what is decided. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Nrf
open FiveG.Sbi

def whoUsesWhichOperationSubject : Subject where
  title := "5G NRF: who uses which operation"
  members := [⟨operationsMayBeUsed.watch⟩, ⟨foreignNrfHasNoAccess.watch⟩, ⟨scpStatusStaysInThePlmn.watch⟩, ⟨operationsNeedTheirFeature.watch⟩, ⟨nrfOffersItsServices.watch⟩, ⟨everyOwnPlmnIdIsServed.watch⟩, ⟨scenarioDecidesTheProcedures.watch⟩,
    ⟨lowerNrfReadsSharedData.watch⟩, ⟨oneUnknownSharedDataIsRead.watch⟩, ⟨severalUnknownSharedDataAreRead.watch⟩]
  scenario := nrfCourseOfUse 1 operationsMayBeUsed.respected ++ nrfCourseOfUse 2 foreignNrfHasNoAccess.respected ++ nrfCourseOfUse 3 scpStatusStaysInThePlmn.respected ++ nrfCourseOfUse 4 operationsNeedTheirFeature.respected ++ nrfCourseOf 5
    nrfOffersItsServices.respected ++ nrfCourseOf 6 everyOwnPlmnIdIsServed.respected ++ nrfCourseOf 7 scenarioDecidesTheProcedures.respected ++ nrfCourseOf 8 lowerNrfReadsSharedData.respected ++ nrfCourseOf 9
    oneUnknownSharedDataIsRead.respected ++ nrfCourseOf 10 severalUnknownSharedDataAreRead.respected
  together := Or.inr (by decide +kernel)

def NRFSetsSubject : Subject where
  title := "5G NRF: NRF sets"
  members := [⟨setSharesItsContext.watch⟩, ⟨setIdentityMayBeLearned.watch⟩, ⟨anyInstanceOfTheSetMayBeUsed.watch⟩, ⟨noNewRegistrationIsNeeded.watch⟩, ⟨nrfMayGiveABinding.watch⟩]
  scenario := nrfCourseOf 1 setSharesItsContext.respected ++ nrfCourseOf 2 setIdentityMayBeLearned.respected ++ nrfCourseOf 3 anyInstanceOfTheSetMayBeUsed.respected ++ nrfCourseOf 4 noNewRegistrationIsNeeded.respected ++ nrfCourseOf 5
    nrfMayGiveABinding.respected
  together := Or.inr (by decide +kernel)

def registrationsSubject : Subject where
  title := "5G NRF: registrations"
  members := [⟨registeredNfIsDiscoverable.watch⟩, ⟨everyNfTypeIsAccepted.watch⟩, ⟨unknownAttributesAreStored.watch⟩, ⟨vendorAttributesCanBeChanged.watch⟩, ⟨capabilitiesAreChecked.watch⟩, ⟨capabilitiesMayBeTold.watch⟩,
    ⟨identityIsUniqueInThePlmn.watch⟩, ⟨upperCaseIsAccepted.watch⟩, ⟨unknownSharedDataMayBeRegistered.watch⟩, ⟨sharedDataMayBeGivenUp.watch⟩, ⟨registeredNrfIsUsed.watch⟩, ⟨patchIsAtomic.watch⟩, ⟨deregistrationRemoves.watch⟩]
  scenario := nrfCourseOf 1 registeredNfIsDiscoverable.respected ++ nrfCourseOf 2 everyNfTypeIsAccepted.respected ++ nrfCourseOf 3 unknownAttributesAreStored.respected ++ nrfCourseOf 4 vendorAttributesCanBeChanged.respected ++ nrfCourseOf 5
    capabilitiesAreChecked.respected ++ nrfCourseOf 6 capabilitiesMayBeTold.respected ++ nrfCourseOf 7 identityIsUniqueInThePlmn.respected ++ nrfCourseOf 8 upperCaseIsAccepted.respected ++ nrfCourseOf 9
    unknownSharedDataMayBeRegistered.respected ++ nrfCourseOf 10 sharedDataMayBeGivenUp.respected ++ nrfCourseOf 11 registeredNrfIsUsed.respected ++ nrfCourseOf 12 patchIsAtomic.respected ++ nrfCourseOf 13
    deregistrationRemoves.respected
  together := Or.inr (by decide +kernel)

def sharedDataHeartBeatsSubject : Subject where
  title := "5G NRF: shared data, heart-beats"
  members := [⟨sharedDataOperationsAreSupported.watch⟩, ⟨configuredSharedDataNeedNoOperation.watch⟩, ⟨sharedDataChangeEverywhere.watch⟩, ⟨oneConsumerConveysTheChange.watch⟩, ⟨heartBeatsArePeriodic.watch⟩, ⟨silentNfIsSuspended.watch⟩,
    ⟨nfIsNotSuspendedTooEarly.watch⟩, ⟨suspendedNfIsNotDiscoverable.watch⟩, ⟨newIntervalWaitsUntilItIsTold.watch⟩, ⟨minorLoadChangesMayBeWithheld.watch⟩]
  scenario := nrfCourseOf 1 sharedDataOperationsAreSupported.respected ++ nrfCourseOf 2 configuredSharedDataNeedNoOperation.respected ++ nrfCourseOf 3 sharedDataChangeEverywhere.respected ++ nrfCourseOf 4 oneConsumerConveysTheChange.respected
    ++ nrfCourseOf 5 heartBeatsArePeriodic.respected ++ nrfCourseOf 6 silentNfIsSuspended.respected ++ nrfCourseOf 7 nfIsNotSuspendedTooEarly.respected ++ nrfCourseOf 8 suspendedNfIsNotDiscoverable.respected ++ nrfCourseOf 9
    newIntervalWaitsUntilItIsTold.respected ++ nrfCourseOf 10 minorLoadChangesMayBeWithheld.respected
  together := Or.inr (by decide +kernel)

def authorizationAndLifeOfSubscriptionsSubject : Subject where
  title := "5G NRF: authorization and life of subscriptions"
  members := [⟨subscriptionIsChecked.watch⟩, ⟨unauthorizedSubscriptionIsRejected.watch⟩, ⟨partlyAuthorizedSetMayBeAccepted.watch⟩, ⟨rightToCompleteProfilesIsVerified.watch⟩, ⟨completeProfilesNeedAuthorization.watch⟩,
    ⟨consumerIsReadyForNotifications.watch⟩, ⟨expiredSubscriptionIsReplaced.watch⟩, ⟨subscriptionMayBeProlonged.watch⟩]
  scenario := nrfCourseOf 1 subscriptionIsChecked.respected ++ nrfCourseOf 2 unauthorizedSubscriptionIsRejected.respected ++ nrfCourseOf 3 partlyAuthorizedSetMayBeAccepted.respected ++ nrfCourseOf 4 rightToCompleteProfilesIsVerified.respected
    ++ nrfCourseOf 5 completeProfilesNeedAuthorization.respected ++ nrfCourseOf 6 consumerIsReadyForNotifications.respected ++ nrfCourseOf 7 expiredSubscriptionIsReplaced.respected ++ nrfCourseOf 8
    subscriptionMayBeProlonged.respected
  together := Or.inr (by decide +kernel)

def resultsThatAreReusedAndPartnerPlmnsSubject : Subject where
  title := "5G NRF: results that are reused, and partner PLMNs"
  members := [⟨reuseIsConsidered.watch⟩, ⟨sameQueryReusesTheResult.watch⟩, ⟨otherQueriesMayReuseTheResult.watch⟩, ⟨reusedResultIsFiltered.watch⟩, ⟨cachedCompleteProfilesMayServe.watch⟩, ⟨cachedAuthorizationIsChecked.watch⟩,
    ⟨unauthorizedRequesterIsNotServed.watch⟩, ⟨sameQueryIsNotSentTwice.watch⟩, ⟨unsupportedParametersAreIgnored.watch⟩, ⟨otherParametersAreProcessed.watch⟩, ⟨ignoredParametersMayBeWeighed.watch⟩,
    ⟨bsfEntriesAreOfTheScenario.watch⟩, ⟨partnerRoutingIsSupported.watch⟩, ⟨partnerRangesMayBeConfigured.watch⟩, ⟨partnerNrfMayBeAsked.watch⟩, ⟨homeNrfMaySimplifyTheResult.watch⟩]
  scenario := nrfCourseOf 1 reuseIsConsidered.respected ++ nrfCourseOf 2 sameQueryReusesTheResult.respected ++ nrfCourseOf 3 otherQueriesMayReuseTheResult.respected ++ nrfCourseOf 4 reusedResultIsFiltered.respected ++ nrfCourseOf 5
    cachedCompleteProfilesMayServe.respected ++ nrfCourseOf 6 cachedAuthorizationIsChecked.respected ++ nrfCourseOf 7 unauthorizedRequesterIsNotServed.respected ++ nrfCourseOf 8 sameQueryIsNotSentTwice.respected ++ nrfCourseOf 9
    unsupportedParametersAreIgnored.respected ++ nrfCourseOf 10 otherParametersAreProcessed.respected ++ nrfCourseOf 11 ignoredParametersMayBeWeighed.respected ++ nrfCourseOf 12 bsfEntriesAreOfTheScenario.respected ++ nrfCourseOf
    13 partnerRoutingIsSupported.respected ++ nrfCourseOf 14 partnerRangesMayBeConfigured.respected ++ nrfCourseOf 15 partnerNrfMayBeAsked.respected ++ nrfCourseOf 16 homeNrfMaySimplifyTheResult.respected
  together := Or.inr (by decide +kernel)

def NRFsOfOtherPlmnsScpDomainsTokensAndBootstrappingSubject : Subject where
  title := "5G NRF: NRFs of other PLMNs, SCP domains, tokens and bootstrapping"
  members := [⟨telescopicNameIsConfigured.watch⟩, ⟨seppNameIsConfigured.watch⟩, ⟨scpNameIsConfigured.watch⟩, ⟨localNrfResolvesTheTarget.watch⟩, ⟨selectionInfoIsForOneType.watch⟩, ⟨selectionInfoIsApplied.watch⟩,
    ⟨routingInformationIsAggregated.watch⟩, ⟨routingChangesAreNotified.watch⟩, ⟨tlsAuthenticatesTheTokenRequest.watch⟩, ⟨ndsAuthenticatesTheTokenRequest.watch⟩, ⟨certificateMayBeCompared.watch⟩, ⟨otherChecksFollow.watch⟩,
    ⟨mismatchEndsTheChecks.watch⟩, ⟨keyRetrievalMayBeOffered.watch⟩, ⟨unknownVersionsAreBootstrapped.watch⟩, ⟨bootstrappingMayServeInThePlmn.watch⟩]
  scenario := nrfCourseOf 1 telescopicNameIsConfigured.respected ++ nrfCourseOf 2 seppNameIsConfigured.respected ++ nrfCourseOf 3 scpNameIsConfigured.respected ++ nrfCourseOf 4 localNrfResolvesTheTarget.respected ++ nrfCourseOf 5
    selectionInfoIsForOneType.respected ++ nrfCourseOf 6 selectionInfoIsApplied.respected ++ nrfCourseOf 7 routingInformationIsAggregated.respected ++ nrfCourseOf 8 routingChangesAreNotified.respected ++ nrfCourseOf 9
    tlsAuthenticatesTheTokenRequest.respected ++ nrfCourseOf 10 ndsAuthenticatesTheTokenRequest.respected ++ nrfCourseOf 11 certificateMayBeCompared.respected ++ nrfCourseOf 12 otherChecksFollow.respected ++ nrfCourseOf 13
    mismatchEndsTheChecks.respected ++ nrfCourseOf 14 keyRetrievalMayBeOffered.respected ++ nrfCourseOf 15 unknownVersionsAreBootstrapped.respected ++ nrfCourseOf 16 bootstrappingMayServeInThePlmn.respected
  together := Or.inr (by decide +kernel)

def selectionOfProducersInCanaryReleaseConditionSubject : Subject where
  title := "5G NRF: selection of producers in Canary Release condition"
  members := [⟨upgradedInstanceBecomesUndiscoverable.watch⟩, ⟨emptiedInstanceMayBeSuspended.watch⟩, ⟨servicesOfTwoReleasesMayStandSideBySide.watch⟩, ⟨precedenceMayBeSet.watch⟩, ⟨canariesWithPrecedenceComeFirst.watch⟩,
    ⟨preferredProducersComeNext.watch⟩, ⟨otherProducersMayComeLast.watch⟩, ⟨profilesAreTakenIntoAccount.watch⟩, ⟨conditionsAreEvaluated.watch⟩, ⟨canaryFlagIsLookedAt.watch⟩, ⟨conditionsTakePrecedence.watch⟩,
    ⟨canaryNeedsItsConditions.watch⟩, ⟨canaryRelayNeedsItsConditions.watch⟩, ⟨matchingCanaryIsPreferred.watch⟩, ⟨exclusiveSelectionTakesCanaries.watch⟩, ⟨exclusiveSelectionExcludesOthers.watch⟩, ⟨scpMaySelectTheProducer.watch⟩,
    ⟨scpGetsTheInformationOnTheUe.watch⟩, ⟨headersMayCarryTheUe.watch⟩]
  scenario := nrfCourseOf 1 upgradedInstanceBecomesUndiscoverable.respected ++ nrfCourseOf 2 emptiedInstanceMayBeSuspended.respected ++ nrfCourseOf 3 servicesOfTwoReleasesMayStandSideBySide.respected ++ nrfCourseOf 4
    precedenceMayBeSet.respected ++ nrfCourseOf 5 canariesWithPrecedenceComeFirst.respected ++ nrfCourseOf 6 preferredProducersComeNext.respected ++ nrfCourseOf 7 otherProducersMayComeLast.respected ++ nrfCourseOf 8
    profilesAreTakenIntoAccount.respected ++ nrfCourseOf 9 conditionsAreEvaluated.respected ++ nrfCourseOf 10 canaryFlagIsLookedAt.respected ++ nrfCourseOf 11 conditionsTakePrecedence.respected ++ nrfCourseOf 12
    canaryNeedsItsConditions.respected ++ nrfCourseOf 13 canaryRelayNeedsItsConditions.respected ++ nrfCourseOf 14 matchingCanaryIsPreferred.respected ++ nrfCourseOf 15 exclusiveSelectionTakesCanaries.respected ++ nrfCourseOf 16
    exclusiveSelectionExcludesOthers.respected ++ nrfCourseOf 17 scpMaySelectTheProducer.respected ++ nrfCourseOf 18 scpGetsTheInformationOnTheUe.respected ++ nrfCourseOf 19 headersMayCarryTheUe.respected
  together := Or.inr (by decide +kernel)

end FiveG.Nrf
