import FiveG.Pfcp.Allocation
import FiveG.Pfcp.AssociationBehaviour
import FiveG.Pfcp.DetectionRules
import FiveG.Pfcp.NodeNotes
import FiveG.Pfcp.SessionFeatures
import FiveG.Pfcp.SessionProcedures
import FiveG.Pfcp.SessionScenarios

/-! The rules of the PFCP sessions, and those of the notes of the node related messages, by subject: what a system must respect together. -/
namespace FiveG.Pfcp

/-- What the two functions do when a PFCP session is established, modified, deleted and reported on. -/
def sessionProcedures : Subject where
  title := "The PFCP procedures of a session"
  members := [⟨newSessionHasItsSeidAndRules.watch⟩, ⟨startTimeMayBeInAnEstablishment.watch⟩, ⟨modificationBringsWhatIsWanted.watch⟩, ⟨updatesHaveOnlyChanges.watch⟩,
    ⟨oneChangeForEachRule.watch⟩, ⟨requestedRulesAreStored.watch⟩, ⟨refusedRequestChangesNothing.watch⟩, ⟨deletionLeavesNothing.watch⟩,
    ⟨cpRemovesTheReferences.watch⟩, ⟨failedEstablishmentNamesTheRule.watch⟩, ⟨failedModificationIsExplained.watch⟩, ⟨partialAcceptanceNeedsTheFeature.watch⟩,
    ⟨requestShouldBeAcceptedInPart.watch⟩, ⟨unknownRuleIsRefused.watch⟩, ⟨pendingUsageComesWithTheDeletion.watch⟩,
    ⟨seidIsReleasedWithTheSession.watch⟩, ⟨whatIsRelatedToASessionIsReported.watch⟩, ⟨deletionByUpNeedsTheFeature.watch⟩, ⟨upMayDeleteASession.watch⟩,
    ⟨sessionDeletedByUpIsGone.watch⟩, ⟨successLetsTheProcedureGoOn.watch⟩, ⟨messagesGoTheirWay.watch⟩, ⟨mayStartProcedures.watch⟩,
    ⟨causeTellsTheOutcome.watch⟩]
  scenario := sessionScenario
  together := Or.inr (by decide +kernel)

/-- What the UP function answers to requests that it cannot accept, and to a restoration that looks like one. -/
def sessionRefusals : Subject where
  title := "Refusing the requests of PFCP sessions"
  members := [⟨noSessionWithoutAssociation.watch⟩, ⟨cpAllocationIsRefused.watch⟩, ⟨restorationKeepsItsFteids.watch⟩, ⟨unknownRuleIsRefused.watch⟩]
  scenario := refusalScenario
  together := Or.inr (by decide +kernel)

/-- How packets travel between the CP function and the UP function, and what is provisioned for that and for other special uses. -/
def dataForwarding : Subject where
  title := "User plane data through the CP function, End Markers, interception and handovers"
  members := [⟨farTowardsTheCpFunction.watch⟩, ⟨headerRemovalTowardsTheCpFunction.watch⟩, ⟨pdrTowardsTheCpFunctionMatchesItsDirection.watch⟩, ⟨pdrFromTheCpFunction.watch⟩,
    ⟨fromTheCpFunctionMayBeMeasured.watch⟩, ⟨farTowardsTheRan.watch⟩, ⟨endMarkersAreForwardedUnchanged.watch⟩, ⟨interceptedTrafficIsDuplicated.watch⟩,
    ⟨forwardingToEps.watch⟩, ⟨forwardingFromEps.watch⟩, ⟨noInterceptionByPfcpIn5gc.watch⟩, ⟨oneFarForEachForwardingTunnel.watch⟩,
    ⟨oneTunnelPerBearerOrSession.watch⟩, ⟨tunnelsMayBePer.watch⟩, ⟨dataMayBeForwarded.watch⟩, ⟨dataTravelsInGtp.watch⟩,
    ⟨onlyTheTunnelHeaderIsAdded.watch⟩, ⟨extensionHeadersAreKept.watch⟩, ⟨whatTheSharedTunnelCarries.watch⟩, ⟨fteidIdentifies.watch⟩,
    ⟨endMarkersAreBuiltWhereConfigured.watch⟩, ⟨upShouldBuildEndMarkers.watch⟩, ⟨endMarkersAreAskedWithTheNewFteid.watch⟩, ⟨oneStandaloneSessionForEndMarkers.watch⟩,
    ⟨endMarkerHasTheOldFteid.watch⟩, ⟨endMarkerGoesAfterTheSwitch.watch⟩, ⟨responseComesAfterTheSwitch.watch⟩, ⟨classifierMayBeInserted.watch⟩,
    ⟨classifierMayBeRemoved.watch⟩, ⟨classifierNeedsItsPduSessionType.watch⟩, ⟨downlinkMayBeForwardedDuringHandover.watch⟩]
  scenario := forwardingScenario
  together := Or.inr (by decide +kernel)

/-- Which function allocates, how it is asked, what it returns, frees and reports. -/
def allocation : Subject where
  title := "Allocating F-TEIDs and UE IP addresses"
  members := [⟨fteidIsAskedOfTheUpFunction.watch⟩, ⟨severalPdrsMayShareAnAllocation.watch⟩, ⟨sharingByEndpointNeedsTheFeature.watch⟩, ⟨whatWasAllocatedIsReturned.watch⟩,
    ⟨sameChooseIdGetsTheSameFteid.watch⟩, ⟨removalFreesTheAllocation.watch⟩, ⟨prefixLengthNeedsTheFeature.watch⟩, ⟨severalAddressesNeedTheFeature.watch⟩,
    ⟨severalAddressesMayBeAssigned.watch⟩, ⟨allocationByUpIsAskedWithItsPool.watch⟩, ⟨poolIdentityMayBeNamed.watch⟩, ⟨delegatedPrefixIsProvisioned.watch⟩,
    ⟨otherPrefixLengthIsIndicated.watch⟩, ⟨fullListOfAddressesIsGiven.watch⟩, ⟨allocatorIsChosenByConfiguration.watch⟩, ⟨smfSetMayLetTheCpAllocate.watch⟩,
    ⟨poolHasOneController.watch⟩, ⟨allocationTakesTheSliceIntoAccount.watch⟩, ⟨serverMayAllocate.watch⟩, ⟨severalServersMayBeDeployed.watch⟩,
    ⟨differentSmfsMayDealWithALease.watch⟩, ⟨leaseMayBeLong.watch⟩, ⟨leaseIsRenewedBeforeItExpires.watch⟩, ⟨highUsageShouldBeReported.watch⟩,
    ⟨usageMayBeReported.watch⟩, ⟨usageComesInAssociationUpdates.watch⟩, ⟨usageNamesItsSlice.watch⟩, ⟨usageMayBeUpdated.watch⟩]
  scenario := allocationScenario
  together := Or.inr (by decide +kernel)

/-- Identities, duties, reports and suspended connections while an association exists. -/
def associationDutiesKept : Subject where
  title := "What an established PFCP association means"
  members := [⟨oneAssociationForAPair.watch⟩, ⟨severalPeersMayBeAssociated.watch⟩, ⟨nodeIdIsANameOrAnAddress.watch⟩, ⟨severalAddressesNeedAName.watch⟩,
    ⟨nodeIdStaysTheSame.watch⟩, ⟨newSeidAddressIsAccepted.watch⟩, ⟨setupGoesToAnAddressFound.watch⟩, ⟨anyAddressFoundMayServeLater.watch⟩,
    ⟨associationBringsDuties.watch⟩, ⟨noNewSessionOnAFunctionThatShutsDown.watch⟩, ⟨sessionRequestsAreTakenInAnAssociation.watch⟩, ⟨vendorElementsMayBeSent.watch⟩,
    ⟨unknownVendorElementIsOptional.watch⟩, ⟨errorIndicationIsActedOn.watch⟩, ⟨reportsLeadToRestoration.watch⟩, ⟨pathChangesAreReported.watch⟩,
    ⟨suspendedPacketsAreDiscarded.watch⟩, ⟨resumedPacketsAreForwarded.watch⟩]
  scenario := dutyScenario
  together := Or.inr (by decide +kernel)

/-- The preparation of a release by both functions, and the sessions that the UP function deletes by itself. -/
def preparedRelease : Subject where
  title := "The Enhanced PFCP Association Release"
  members := [⟨nodeIdStaysTheSame.watch⟩, ⟨sessionRequestsAreTakenInAnAssociation.watch⟩, ⟨releaseIsPreparedByBoth.watch⟩, ⟨noEnhancedReleaseWithinASet.watch⟩,
    ⟨noNewSessionAfterThePreparation.watch⟩, ⟨preparationIsAccepted.watch⟩, ⟨endOfASessionIsReported.watch⟩, ⟨lastUsageIsTerminatedByUp.watch⟩,
    ⟨lastReportSaysThatTheSessionIsDeleted.watch⟩, ⟨deletionByUpNeedsTheFeature.watch⟩, ⟨upMayDeleteASession.watch⟩, ⟨sessionDeletedByUpIsGone.watch⟩]
  scenario := preparedReleaseScenario
  together := Or.inr (by decide +kernel)

/-- What optional features bring to a PFCP session. -/
def sessionFeatures : Subject where
  title := "Inactivity, traces, measurements, framed routes and pre-defined PDRs"
  members := [⟨inactivityMayBeWatched.watch⟩, ⟨inactivityTimerMayBeUpdated.watch⟩, ⟨newSliceTimerIsPassedOn.watch⟩, ⟨inactivityIsReportedOnlyWhenWatched.watch⟩,
    ⟨packetsAreProcessedAfterTheReport.watch⟩, ⟨inactivityPerPdrNeedsTheFeature.watch⟩, ⟨inactivityPerPdrMayBeWatched.watch⟩, ⟨tracesNeedTheirFeatures.watch⟩,
    ⟨measurementsOnlyHaveNoEvents.watch⟩, ⟨oneTraceAtATime.watch⟩, ⟨tracesMayBeActivated.watch⟩, ⟨collectorUriMayBeIncluded.watch⟩,
    ⟨traceMayBeEnded.watch⟩, ⟨announcedMeasurementsAreTaken.watch⟩, ⟨measurementsAreActivatedOnRequest.watch⟩, ⟨measurementsGetTheirSrr.watch⟩,
    ⟨measurementsNeedTheirSrr.watch⟩, ⟨measurementsGoToTheCollector.watch⟩, ⟨framedRoutesNeedTheFeature.watch⟩, ⟨framedRoutesMayBeProvisioned.watch⟩,
    ⟨framedRoutesAreMatched.watch⟩, ⟨predefinedPdrsNeedTheFeature.watch⟩, ⟨predefinedPdrsAreConfiguredFirst.watch⟩, ⟨activationHasEndpointAndPrecedence.watch⟩,
    ⟨predefinedPdrsMayBeActivated.watch⟩, ⟨activationMayBringMore.watch⟩, ⟨predefinedPdrsMayBeChanged.watch⟩, ⟨packetMatchesAPredefinedPdr.watch⟩,
    ⟨provisionedRulesCompleteThePredefined.watch⟩]
  scenario := featureScenario
  together := Or.inr (by decide +kernel)

/-- What an association setup and the first messages after it have to respect besides the tables. -/
def tableNotes : Subject where
  title := "The notes under the tables of the node related messages, and the mandatory features"
  members := [⟨multipleValuesNeedTheFeature.watch⟩, ⟨pathControlNamesItsPaths.watch⟩, ⟨measurementOrFailure.watch⟩, ⟨reportTellsItsNwTt.watch⟩,
    ⟨startTimeOfASetupIsIgnored.watch⟩, ⟨silentUpfMayInspect.watch⟩, ⟨untoldInspectionIsConfiguredOrAssumed.watch⟩, ⟨mandatoryFlagsAreSet.watch⟩,
    ⟨featuresGoTogether.watch⟩, ⟨severalValuesMayBeProvisioned.watch⟩]
  scenario := noteScenario
  together := Or.inr (by decide +kernel)

end FiveG.Pfcp
