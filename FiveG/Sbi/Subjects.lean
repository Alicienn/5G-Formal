import FiveG.Sbi.Scenarios

/-! The subjects of the use of HTTP by network functions (29.500 5.2). Each has a course of events where all its rules are at work. -/
namespace FiveG.Sbi

def headerSubject : Subject where
  title := "5G services: the headers of a message"
  members := [⟨requiredStandardHeadersAreThere.watch⟩, ⟨requiredCustomHeadersAreThere.watch⟩, ⟨recommendedStandardHeadersAreThere.watch⟩, ⟨recommendedCustomHeadersAreThere.watch⟩, ⟨standardHeadersMayBeUsed.watch⟩,
    ⟨mandatoryCustomHeadersMayBeUsed.watch⟩, ⟨optionalCustomHeadersMayBeUsed.watch⟩, ⟨discoveryHeadersMayBeInAnyMessage.watch⟩, ⟨relaysInsertVia.watch⟩, ⟨viaNamesTheRelay.watch⟩,
    ⟨scpForwardsUserAgent.watch⟩, ⟨networkIdIsNotInsertedTwice.watch⟩, ⟨relaysMayUpdatePeers.watch⟩, ⟨userAgentTellsTheType.watch⟩, ⟨userAgentStartsWithTheType.watch⟩, ⟨serverHasTheFormat.watch⟩,
    ⟨serverNamesAKnownType.watch⟩, ⟨ageIsForCachedResponses.watch⟩, ⟨customHeadersFollowTheirGrammar.watch⟩, ⟨customValuesHaveNoOuterSpace.watch⟩, ⟨percentEncodingIsForOthers.watch⟩,
    ⟨instanceIdsAreUuids.watch⟩, ⟨definedNamesAreWellFormed.watch⟩, ⟨ruleNamesHaveTheUsualForm.watch⟩, ⟨mandatoryHeadersTellTheTruth.watch⟩, ⟨bindingsTellTheTruth.watch⟩,
    ⟨optionalHeadersTellTheTruth.watch⟩, ⟨callbackNamesTheOperation.watch⟩, ⟨callbackHasTheVersion.watch⟩, ⟨timestampIsTheBestKnown.watch⟩, ⟨purposeIsTheIntendedOne.watch⟩,
    ⟨correlationValuesHaveTheirFormat.watch⟩]
  scenario := headerScenario
  together := Or.inr (by decide +kernel)

def bindingSubject : Subject where
  title := "5G services: binding indications"
  members := [⟨levelHasItsEntity.watch⟩, ⟨serviceSetOfTheInstance.watch⟩, ⟨backupAmfIsWithoutSet.watch⟩, ⟨scopeHasDefinedValues.watch⟩, ⟨correlationIsInTheEndpoint.watch⟩, ⟨oldGroupHasItsSuccessor.watch⟩,
    ⟨uriBaseIsForGroups.watch⟩, ⟨exclusiveBindingIsToAnInstance.watch⟩, ⟨exclusiveBindingIsUnderstood.watch⟩, ⟨bindingsMayHaveMore.watch⟩, ⟨groupIdMayBeAUuid.watch⟩, ⟨prefixIsInTheCallbackUri.watch⟩,
    ⟨prefixMayBeGiven.watch⟩, ⟨prefixIdentifiesOneInstance.watch⟩, ⟨groupIdIsUnique.watch⟩, ⟨updateAppliesToAllContexts.watch⟩, ⟨backupNfIsUsed.watch⟩, ⟨exclusiveBindingIsNoChoice.watch⟩,
    ⟨exclusiveTargetHasNoRoutingBinding.watch⟩, ⟨restrictedNotificationHasNoBinding.watch⟩, ⟨producerGivesTheNrfOfTheConsumer.watch⟩, ⟨restrictionMayNameTheCallback.watch⟩, ⟨absencesAreUnderstood.watch⟩]
  scenario := bindingScenario
  together := Or.inr (by decide +kernel)

def loadSubject : Subject where
  title := "5G services: load, overload, source network and peers"
  members := [⟨controlScopeFitsTheSender.watch⟩, ⟨serviceInstanceHasItsNf.watch⟩, ⟨sliceIsAnObject.watch⟩, ⟨smfMayControlBySlice.watch⟩, ⟨capacityMayBeGiven.watch⟩, ⟨registrationTimersMayBeExtended.watch⟩,
    ⟨overloadInfoExpires.watch⟩, ⟨extensionMayBeIgnored.watch⟩, ⟨lastKnownInstanceIsAssumed.watch⟩, ⟨configuredNetworkIsSaid.watch⟩, ⟨srcNamesTheInserter.watch⟩, ⟨seppVerifiesTheNetwork.watch⟩,
    ⟨seppRejectsAnotherNetwork.watch⟩, ⟨serviceInstanceComesWithItsNf.watch⟩, ⟨relayParametersAreOfTheirRelay.watch⟩, ⟨peerNamesHaveTheirFormat.watch⟩, ⟨nextRelayIsNamed.watch⟩,
    ⟨seppMayNameTheNextSepp.watch⟩, ⟨fqdnsAreForTheirMessages.watch⟩, ⟨sourceIsNamed.watch⟩, ⟨destinationIsNamed.watch⟩]
  scenario := loadScenario
  together := Or.inr (by decide +kernel)

def informationSubject : Subject where
  title := "5G services: credentials, discovery factors and selection"
  members := [⟨assertionHasItsClaims.watch⟩, ⟨assertionTellsTheTruth.watch⟩, ⟨tokenServiceIsGiven.watch⟩, ⟨tokenIsAskedThere.watch⟩, ⟨consumerNrfHasDiscovery.watch⟩, ⟨consumerNrfMayHaveManagement.watch⟩,
    ⟨consumerInfoMayHaveMore.watch⟩, ⟨scopeNamesTheService.watch⟩, ⟨otherScopesAreOthers.watch⟩, ⟨factorsAreConveyed.watch⟩, ⟨factorsAreWrittenAsParameters.watch⟩, ⟨mandatoryFactorsAreThere.watch⟩,
    ⟨scpReselectsWhenAsked.watch⟩, ⟨scpAvoidsTheExcluded.watch⟩, ⟨scpCombinesTheCriteria.watch⟩, ⟨reselectionIsTheSameEverywhere.watch⟩, ⟨excludedInstanceIsIdentified.watch⟩,
    ⟨excludedTargetsAreNamed.watch⟩, ⟨excludedSetMayBeNamed.watch⟩, ⟨responseInfoIsTrueOrFalse.watch⟩, ⟨triedServersNeedARetransmission.watch⟩, ⟨triedServersMayBeNamed.watch⟩, ⟨reasonIsDefined.watch⟩,
    ⟨retransmissionIsSaid.watch⟩, ⟨redirectionIsSaid.watch⟩, ⟨causesFollowTheReason.watch⟩, ⟨previousNfMayBeNamed.watch⟩, ⟨idempotencyKeyMayBeAUuid.watch⟩, ⟨requestInfoMayBeUsed.watch⟩,
    ⟨seppEvaluatesThePurpose.watch⟩, ⟨seppEvaluatesAReceivedPurpose.watch⟩]
  scenario := informationScenario
  together := Or.inr (by decide +kernel)

def statusSubject : Subject where
  title := "5G services: status codes and errors"
  members := [⟨mandatoryHeadersAreProcessed.watch⟩, ⟨otherHeadersMayBeProcessed.watch⟩, ⟨cacheDirectivesAreSupported.watch⟩, ⟨statusCodesAreProcessed.watch⟩, ⟨problemDetailsAreProcessed.watch⟩,
    ⟨serversGenerateStatusCodes.watch⟩, ⟨clientsHandleTheOtherClasses.watch⟩, ⟨newOptionalElementsAreSafe.watch⟩, ⟨nfRejectsWithTheRightCode.watch⟩, ⟨relayRejectsTooLarge.watch⟩, ⟨loopIsRejected.watch⟩,
    ⟨excessiveTrafficIsRejected.watch⟩, ⟨nonCompliantRequestIsRejected.watch⟩, ⟨failureIsTold.watch⟩, ⟨causeGoesWithItsCode.watch⟩, ⟨invalidParametersAreListed.watch⟩, ⟨congestionMayHaveRetryAfter.watch⟩,
    ⟨wrongFixedPathMayBeBare.watch⟩, ⟨statusIsOfTheTables.watch⟩, ⟨relayMayRedirect.watch⟩, ⟨patchResultMayBeGiven.watch⟩, ⟨unsupportedQueryIsHandled.watch⟩, ⟨notApplicableCodesAreNotUsed.watch⟩,
    ⟨okHasABody.watch⟩, ⟨restIsProcessed.watch⟩, ⟨unknownElementsMayBeDiscarded.watch⟩, ⟨nonCompliantResponseStops.watch⟩, ⟨unknownAttributesOfAPatch.watch⟩, ⟨unsupportedPatchIsIgnored.watch⟩,
    ⟨unlistedSuccessIsTreatedAs200Or204.watch⟩, ⟨unrecognizedCodeIsTheClass.watch⟩, ⟨clientMayFollowTheGuidelines.watch⟩, ⟨relayForwardsStatusCodes.watch⟩, ⟨relayGeneratesStatusCodes.watch⟩,
    ⟨congestedConsumerIsIdentified.watch⟩, ⟨failoverMayReselect.watch⟩, ⟨failedNfIsLeftAlone.watch⟩]
  scenario := statusScenario
  together := Or.inr (by decide +kernel)

def connectionSubject : Subject where
  title := "5G services: connections, retries and duplicates"
  members := [⟨http2IsUsed.watch⟩, ⟨peerIsAHostAndAPort.watch⟩, ⟨connectionsAreSupported.watch⟩, ⟨pushAndServerTestsAreOptional.watch⟩, ⟨producerMayPush.watch⟩, ⟨consumerMayDisablePush.watch⟩,
    ⟨exhaustedConnectionIsReplaced.watch⟩, ⟨pingIsAcknowledged.watch⟩, ⟨failureIsHandledAsAnError.watch⟩, ⟨notAllConnectionsAreExhausted.watch⟩, ⟨shutdownIsWithoutError.watch⟩,
    ⟨streamsInProgressAreFinished.watch⟩, ⟨pingEverySixtySeconds.watch⟩, ⟨idempotentRequestsMayBeRetried.watch⟩, ⟨conditionalRequestsMayProtect.watch⟩, ⟨retriesAreLimited.watch⟩,
    ⟨alternativeServerIsPreferred.watch⟩, ⟨noRetriesMeansOnce.watch⟩, ⟨noRetryAtAlternatives.watch⟩, ⟨keyStaysTheSame.watch⟩, ⟨unprocessedRequestIsRetried.watch⟩, ⟨retriesStopInGeneralOverload.watch⟩,
    ⟨stateMayBeReconciled.watch⟩, ⟨contextIsFollowed.watch⟩, ⟨duplicatesMayBeDetected.watch⟩, ⟨nonIdempotentRequestHasAKey.watch⟩, ⟨keyIsNotReused.watch⟩, ⟨scpForwardsTheKey.watch⟩,
    ⟨serverMayUseTheKey.watch⟩, ⟨zeroIsTheHighestPriority.watch⟩]
  scenario := connectionScenario
  together := Or.inr (by decide +kernel)

def encodingSubject : Subject where
  title := "5G services: encoding of URIs and form bodies"
  members := [⟨uriComponentsAreEncoded.watch⟩, ⟨formBodiesAreEncoded.watch⟩, ⟨otherCharactersMayBeEncoded.watch⟩, ⟨reservedCharactersStayDelimiters.watch⟩, ⟨receivedUriIsDecoded.watch⟩]
  scenario := encodingScenario
  together := Or.inr (by decide +kernel)

end FiveG.Sbi
