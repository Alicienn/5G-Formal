import FiveG.Pfcp.NodeScenarios

/-! The subjects of the PFCP node related procedures (29.244 6.2, 7.4). Each has a course of events where all its rules are at work. -/
namespace FiveG.Pfcp

def exchangeSubject : Subject where
  title := "PFCP nodes: requests, responses and causes"
  members := [⟨mandatoryElementsPresent.watch⟩, ⟨conditionalElementsPresent.watch⟩, ⟨recommendedElementsPresent.watch⟩, ⟨requestsAreAnswered.watch⟩, ⟨unsupportedVersionIsAnswered.watch⟩, ⟨responsesFollowRequests.watch⟩,
    ⟨messagesGoTheirWay.watch⟩, ⟨mayStartProcedures.watch⟩, ⟨everyEntityMayProbe.watch⟩, ⟨eachPurposeHasItsProcedure.watch⟩, ⟨causeTellsTheOutcome.watch⟩, ⟨unknownNodeIsRefused.watch⟩,
    ⟨releaseIsAlwaysAccepted.watch⟩, ⟨successMeansDone.watch⟩, ⟨versionRefusalIsOnlyAHeader.watch⟩, ⟨versionRefusalTellsTheHighest.watch⟩]
  scenario := exchangeScenario
  together := Or.inr (by decide +kernel)

def associationSubject : Subject where
  title := "PFCP nodes: setting up and updating an association"
  members := [⟨mandatoryElementsPresent.watch⟩, ⟨conditionalElementsPresent.watch⟩, ⟨recommendedElementsPresent.watch⟩, ⟨optionalElementsPresent.watch⟩, ⟨noElementOutsideItsCondition.watch⟩, ⟨noElementWhereNotApplicable.watch⟩,
    ⟨severalElementsAllowed.watch⟩, ⟨noMoreElementsThanAllowed.watch⟩, ⟨elementsSayWhatTheTableWants.watch⟩, ⟨requestsAreAnswered.watch⟩, ⟨mayStartProcedures.watch⟩, ⟨eachPurposeHasItsProcedure.watch⟩, ⟨causeTellsTheOutcome.watch⟩,
    ⟨peerAddressIsRetrieved.watch⟩, ⟨interfacesAreConfiguredOrLookedUp.watch⟩, ⟨upSetsUpWithItsCpFunctions.watch⟩, ⟨sessionsComeAfterTheAssociation.watch⟩, ⟨nodeIdIdentifiesTheAssociation.watch⟩, ⟨secondSetupReplacesTheFirst.watch⟩,
    ⟨sessionsAreRetainedOnRequest.watch⟩, ⟨flagsSayWhatIsTrue.watch⟩, ⟨updateReplacesWhatWasStored.watch⟩, ⟨nullLengthStopsTheMeasurements.watch⟩]
  scenario := associationScenario
  together := Or.inr (by decide +kernel)

def releaseSubject : Subject where
  title := "PFCP nodes: releasing an association"
  members := [⟨mandatoryElementsPresent.watch⟩, ⟨noElementOutsideItsCondition.watch⟩, ⟨elementsSayWhatTheTableWants.watch⟩, ⟨requestsAreAnswered.watch⟩, ⟨messagesGoTheirWay.watch⟩, ⟨causeTellsTheOutcome.watch⟩,
    ⟨releaseIsAlwaysAccepted.watch⟩, ⟨sessionsComeAfterTheAssociation.watch⟩, ⟨releaseMayBePrepared.watch⟩, ⟨preparationNeedsBothFunctions.watch⟩, ⟨upMayAskForTheRelease.watch⟩, ⟨releaseMayBeGraceful.watch⟩,
    ⟨associationStaysUntilTheRelease.watch⟩, ⟨releaseDeletesTheAssociation.watch⟩, ⟨mayReleaseLocally.watch⟩, ⟨noLocalReleaseBefore.watch⟩, ⟨responseComesBeforeTheReports.watch⟩, ⟨finalUsageIsReported.watch⟩,
    ⟨endOfReportsIsTold.watch⟩, ⟨endOfReportsIsNotToldBefore.watch⟩, ⟨cpReleasesOnRequest.watch⟩, ⟨endOfReportsBringsTheRelease.watch⟩, ⟨noNewSessionInTheGracefulPeriod.watch⟩, ⟨finalReportsAreCollected.watch⟩,
    ⟨sessionsEndWithTheAssociation.watch⟩]
  scenario := releaseScenario
  together := Or.inr (by decide +kernel)

def controlSubject : Subject where
  title := "PFCP nodes: load control and overload control"
  members := [⟨mandatoryElementsPresent.watch⟩, ⟨conditionalElementsPresent.watch⟩, ⟨optionalElementsPresent.watch⟩, ⟨noElementOutsideItsCondition.watch⟩, ⟨noElementWhereNotApplicable.watch⟩, ⟨elementsSayWhatTheTableWants.watch⟩,
    ⟨featuresAreOptional.watch⟩, ⟨controlParametersSupported.watch⟩, ⟨lossSupported.watch⟩, ⟨mandatoryCapabilitiesSupported.watch⟩, ⟨setupByUpMayBeSupported.watch⟩, ⟨controlsAreIndependent.watch⟩,
    ⟨mayTellItsLoad.watch⟩, ⟨oneInstanceOfEach.watch⟩, ⟨controlAddsNoSignalling.watch⟩, ⟨controlAddsNoLoad.watch⟩, ⟨overloadCalculationIsLight.watch⟩, ⟨numberFollowsTheContent.watch⟩,
    ⟨timeMayBeTheNumber.watch⟩, ⟨metricIsAPercentage.watch⟩, ⟨metricIsTheCurrentValue.watch⟩, ⟨reductionTellsOverload.watch⟩, ⟨overloadMayBeOfTheNode.watch⟩, ⟨scopeIsIndicated.watch⟩,
    ⟨uncriticalParameterMayBeSent.watch⟩, ⟨criticalParameterNeedsSupport.watch⟩, ⟨smallVariationsAreKept.watch⟩, ⟨largerVariationsAreEnough.watch⟩, ⟨newInformationArrivesInTime.watch⟩, ⟨waysOfInclusion.watch⟩,
    ⟨newestInformationIsKept.watch⟩, ⟨lowerNumberAfterResetIsProcessed.watch⟩, ⟨numberTellsTheChange.watch⟩, ⟨sameNumberMayBeDiscarded.watch⟩, ⟨informationHasItsScope.watch⟩, ⟨parametersAreUsedTogether.watch⟩,
    ⟨anyMessageMayBringIt.watch⟩, ⟨loadTriggersNoMitigation.watch⟩, ⟨overloadLastsItsPeriod.watch⟩, ⟨usageLastsItsTime.watch⟩, ⟨overloadedAsksForReduction.watch⟩, ⟨reductionIsAdjusted.watch⟩]
  scenario := controlScenario
  together := Or.inr (by decide +kernel)

def throttlingSubject : Subject where
  title := "PFCP nodes: message throttling and message priority"
  members := [⟨mayTellItsLoad.watch⟩, ⟨metricIsTheCurrentValue.watch⟩, ⟨reductionTellsOverload.watch⟩, ⟨overloadedAsksForReduction.watch⟩, ⟨reductionIsAdjusted.watch⟩, ⟨reducesAsRequested.watch⟩,
    ⟨lossIsUsed.watch⟩, ⟨onlyRequestsAreThrottled.watch⟩, ⟨throttledRequestsAreRedirectedOrFail.watch⟩, ⟨priorityTrafficIsLast.watch⟩, ⟨lowPriorityIsFirst.watch⟩, ⟨priorityMayBeDerivedFrom.watch⟩,
    ⟨priorityUsersKeepTheirTreatment.watch⟩, ⟨overloadedMayRankIncoming.watch⟩, ⟨priorityIsUsedByPolicy.watch⟩, ⟨responseHasThePriorityOfItsRequest.watch⟩, ⟨priorityTrafficRanksHighest.watch⟩, ⟨highestBearerCounts.watch⟩,
    ⟨requestWithoutPriorityGetsTheDefault.watch⟩, ⟨responseWithoutPriorityGetsItsRequests.watch⟩, ⟨priorityIsSupportedEverywhere.watch⟩, ⟨sessionsComeAfterTheAssociation.watch⟩]
  scenario := throttlingScenario
  together := Or.inr (by decide +kernel)

def pfdSubject : Subject where
  title := "PFCP nodes: Packet Flow Descriptions"
  members := [⟨mandatoryElementsPresent.watch⟩, ⟨conditionalElementsPresent.watch⟩, ⟨recommendedElementsPresent.watch⟩, ⟨optionalElementsPresent.watch⟩, ⟨noElementOutsideItsCondition.watch⟩, ⟨noElementWhereNotApplicable.watch⟩,
    ⟨severalElementsAllowed.watch⟩, ⟨noMoreElementsThanAllowed.watch⟩, ⟨elementsSayWhatTheTableWants.watch⟩, ⟨requestsAreAnswered.watch⟩, ⟨messagesGoTheirWay.watch⟩, ⟨eachPurposeHasItsProcedure.watch⟩, ⟨causeTellsTheOutcome.watch⟩,
    ⟨successMeansDone.watch⟩, ⟨partialSuccessHasItsClause.watch⟩, ⟨requestHasTheFullSet.watch⟩, ⟨supportIsAnnounced.watch⟩, ⟨pfdsAreReplaced.watch⟩, ⟨failedPfdsAreRefused.watch⟩,
    ⟨refusedPfdsAreDiscarded.watch⟩, ⟨pfdsShouldBeAcceptedInPart.watch⟩, ⟨pfdsApplyToAllSessions.watch⟩, ⟨lostApplicationIsReported.watch⟩]
  scenario := pfdScenario
  together := Or.inr (by decide +kernel)

def reportSubject : Subject where
  title := "PFCP nodes: node reports and sets of sessions"
  members := [⟨mandatoryElementsPresent.watch⟩, ⟨conditionalElementsPresent.watch⟩, ⟨optionalElementsPresent.watch⟩, ⟨noElementOutsideItsCondition.watch⟩, ⟨noElementWhereNotApplicable.watch⟩, ⟨severalElementsAllowed.watch⟩,
    ⟨elementsSayWhatTheTableWants.watch⟩, ⟨requestsAreAnswered.watch⟩, ⟨responsesFollowRequests.watch⟩, ⟨messagesGoTheirWay.watch⟩, ⟨eachPurposeHasItsProcedure.watch⟩, ⟨causeTellsTheOutcome.watch⟩,
    ⟨successMeansDone.watch⟩, ⟨driftIsReportedBeyondItsThreshold.watch⟩, ⟨setModificationNeedsTheFeature.watch⟩, ⟨reportsGoToTheAlternative.watch⟩]
  scenario := reportScenario
  together := Or.inr (by decide +kernel)

end FiveG.Pfcp
