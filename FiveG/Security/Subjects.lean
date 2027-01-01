import FiveG.Security.TrafficProtection
import FiveG.Security.SubscriberAndRan
import FiveG.Security.CoreRequirements
import FiveG.Security.Interconnection
import FiveG.Security.AuthenticationStart
import FiveG.Security.Authentication
import FiveG.Security.HomeControl
import FiveG.Security.Keys
import FiveG.Security.Contexts

/-! The rules of this folder put together by subject. In each scenario every rule meets the first case of its table, and is followed: a node for each rule. -/
namespace FiveG.Security

def generalSubject : Subject where
  title := "5G security: general requirements (33.501 5.1 and 5.11)"
  members := [⟨weakerProtectionIsNotAccepted.watch⟩, ⟨subscriberIsAuthenticated.watch⟩, ⟨servingNetworkIsAuthenticatedByKeys.watch⟩, ⟨ueIsAuthorised.watch⟩, ⟨unauthorisedServingNetworkGetsNoSuccess.watch⟩, ⟨unauthorisedAccessNetworkGetsNoKeys.watch⟩, ⟨unauthenticatedEmergencyIsSupported.watch⟩, ⟨unauthenticatedEmergencyIsNotSupportedWhereForbidden.watch⟩, ⟨keyLengthsAreSupported.watch⟩, ⟨protectionKeysDependOnTheAlgorithm.watch⟩, ⟨algorithmHasItsIdentifier.watch⟩, ⟨algorithmHasNoOtherIdentifier.watch⟩, ⟨algorithmsAreBuiltOnTheirCipher.watch⟩, ⟨connectedUeHasAgreedAlgorithms.watch⟩, ⟨selectedAlgorithmFitsUeAndConfiguration.watch⟩, ⟨capabilitiesCoverEachLevel.watch⟩, ⟨selectionIsToldUnderIntegrity.watch⟩, ⟨asAndNasAlgorithmsMayDiffer.watch⟩]
  scenario := securityCourse 1 weakerProtectionIsNotAccepted.respected ++
    securityCourse 2 subscriberIsAuthenticated.respected ++
    securityCourse 3 servingNetworkIsAuthenticatedByKeys.respected ++
    securityCourse 4 ueIsAuthorised.respected ++
    securityCourse 5 unauthorisedServingNetworkGetsNoSuccess.respected ++
    securityCourse 6 unauthorisedAccessNetworkGetsNoKeys.respected ++
    securityCourse 7 unauthenticatedEmergencyIsSupported.respected ++
    securityCourse 8 unauthenticatedEmergencyIsNotSupportedWhereForbidden.respected ++
    securityCourse 9 keyLengthsAreSupported.respected ++
    securityCourse 10 protectionKeysDependOnTheAlgorithm.respected ++
    securityCourse 11 algorithmHasItsIdentifier.respected ++
    securityCourse 12 algorithmHasNoOtherIdentifier.respected ++
    securityCourse 13 algorithmsAreBuiltOnTheirCipher.respected ++
    securityCourse 14 connectedUeHasAgreedAlgorithms.respected ++
    securityCourse 15 selectedAlgorithmFitsUeAndConfiguration.respected ++
    securityCourse 16 capabilitiesCoverEachLevel.respected ++
    securityCourse 17 selectionIsToldUnderIntegrity.respected ++
    securityCourse 18 asAndNasAlgorithmsMayDiffer.respected
  together := Or.inr (by decide +kernel)

def trafficSubject : Subject where
  title := "5G security: the UE protects its traffic (33.501 5.2.1 to 5.2.3, with the gNB and the AMF)"
  members := [⟨ueSupportsNgEnbProtection.watch⟩, ⟨ueTellsNgEnbIntegrity.watch⟩, ⟨peiIsStoredSafely.watch⟩, ⟨ueSupportsCiphering.watch⟩, ⟨ueSupportsIntegrity.watch⟩, ⟨ueActivatesUserPlaneProtection.watch⟩, ⟨ueActivatesNoOtherUserPlaneProtection.watch⟩, ⟨cipheringAlgorithmsAreImplemented.watch⟩, ⟨zucCipheringMayBeImplemented.watch⟩, ⟨integrityAlgorithmsAreImplemented.watch⟩, ⟨zucIntegrityMayBeImplemented.watch⟩, ⟨ueImplementsLteAlgorithms.watch⟩, ⟨cipheringIsOptional.watch⟩, ⟨cipheringIsUsedWherePermitted.watch⟩, ⟨userDataIntegrityIsOptional.watch⟩, ⟨userDataHasNoNullIntegrity.watch⟩, ⟨nasSignallingHasIntegrity.watch⟩, ⟨rrcSignallingHasRealIntegrity.watch⟩, ⟨amfSignallingHasRealIntegrity.watch⟩, ⟨nullIntegrityIsForEmergencyOnly.watch⟩, ⟨nullIntegrityIsAllowedInEmergency.watch⟩]
  scenario := securityCourse 1 ueSupportsNgEnbProtection.respected ++
    securityCourse 2 ueTellsNgEnbIntegrity.respected ++
    securityCourse 3 peiIsStoredSafely.respected ++
    securityCourse 4 ueSupportsCiphering.respected ++
    securityCourse 5 ueSupportsIntegrity.respected ++
    securityCourse 6 ueActivatesUserPlaneProtection.respected ++
    securityCourse 7 ueActivatesNoOtherUserPlaneProtection.respected ++
    securityCourse 8 cipheringAlgorithmsAreImplemented.respected ++
    securityCourse 9 zucCipheringMayBeImplemented.respected ++
    securityCourse 10 integrityAlgorithmsAreImplemented.respected ++
    securityCourse 11 zucIntegrityMayBeImplemented.respected ++
    securityCourse 12 ueImplementsLteAlgorithms.respected ++
    securityCourse 13 cipheringIsOptional.respected ++
    securityCourse 14 cipheringIsUsedWherePermitted.respected ++
    securityCourse 15 userDataIntegrityIsOptional.respected ++
    securityCourse 16 userDataHasNoNullIntegrity.respected ++
    securityCourse 17 nasSignallingHasIntegrity.respected ++
    securityCourse 18 rrcSignallingHasRealIntegrity.respected ++
    securityCourse 19 amfSignallingHasRealIntegrity.respected ++
    securityCourse 20 nullIntegrityIsForEmergencyOnly.respected ++
    securityCourse 21 nullIntegrityIsAllowedInEmergency.respected
  together := Or.inr (by decide +kernel)

def subscriberSubject : Subject where
  title := "5G security: the credentials and the privacy of the subscriber in the UE (33.501 5.2.4, 5.2.5, 5.12)"
  members := [⟨credentialsAreInTamperResistantHardware.watch⟩, ⟨longTermKeyIsNeverClearOutside.watch⟩, ⟨authenticationRunsInTamperResistantHardware.watch⟩, ⟨uePrivacyIsSupported.watch⟩, ⟨supiIsNotSentInClear.watch⟩, ⟨supiMayBeClearInEmergency.watch⟩, ⟨privacyDataIsInTheUsim.watch⟩, ⟨sucierIsTheOneIndicated.watch⟩, ⟨sucierIsNoOther.watch⟩, ⟨nullSchemeWithoutKey.watch⟩, ⟨routingIndicatorDefault.watch⟩, ⟨routingIndicatorNoDefault.watch⟩, ⟨privacyIsControlledByTheHomeNetwork.watch⟩, ⟨peiWaitsForNasSecurity.watch⟩, ⟨peiInEmergency.watch⟩, ⟨residentialGatewayHasAUicc.watch⟩, ⟨residentialGatewayStoresTheKey.watch⟩, ⟨residentialGatewayIsAUe.watch⟩, ⟨securityIsVisible.watch⟩, ⟨servingNetworkIsVisible.watch⟩, ⟨usimAccessIsConfigurable.watch⟩]
  scenario := securityCourse 1 credentialsAreInTamperResistantHardware.respected ++
    securityCourse 2 longTermKeyIsNeverClearOutside.respected ++
    securityCourse 3 authenticationRunsInTamperResistantHardware.respected ++
    securityCourse 4 uePrivacyIsSupported.respected ++
    securityCourse 5 supiIsNotSentInClear.respected ++
    securityCourse 6 supiMayBeClearInEmergency.respected ++
    securityCourse 7 privacyDataIsInTheUsim.respected ++
    securityCourse 8 sucierIsTheOneIndicated.respected ++
    securityCourse 9 sucierIsNoOther.respected ++
    securityCourse 10 nullSchemeWithoutKey.respected ++
    securityCourse 11 routingIndicatorDefault.respected ++
    securityCourse 12 routingIndicatorNoDefault.respected ++
    securityCourse 13 privacyIsControlledByTheHomeNetwork.respected ++
    securityCourse 14 peiWaitsForNasSecurity.respected ++
    securityCourse 15 peiInEmergency.respected ++
    securityCourse 16 residentialGatewayHasAUicc.respected ++
    securityCourse 17 residentialGatewayStoresTheKey.respected ++
    securityCourse 18 residentialGatewayIsAUe.respected ++
    securityCourse 19 securityIsVisible.respected ++
    securityCourse 20 servingNetworkIsVisible.respected ++
    securityCourse 21 usimAccessIsConfigurable.respected
  together := Or.inr (by decide +kernel)

def ranSubject : Subject where
  title := "5G security: the gNB and the ng-eNB (33.501 5.3 and 5.4)"
  members := [⟨gnbSupportsCiphering.watch⟩, ⟨gnbSupportsIntegrity.watch⟩, ⟨gnbFollowsThePolicy.watch⟩, ⟨gnbActivatesNothingAgainstThePolicy.watch⟩, ⟨nullIntegrityIsDisabled.watch⟩, ⟨gnbAuthenticatesItsManagement.watch⟩, ⟨gnbSupportsEnrolment.watch⟩, ⟨gnbManagementTrafficIsProtected.watch⟩, ⟨gnbSupportsAssociations.watch⟩, ⟨gnbAssociationsAreMutual.watch⟩, ⟨gnbRefusesUnauthorisedChange.watch⟩, ⟨gnbUsesAuthorisedSoftware.watch⟩, ⟨gnbBootsSecurely.watch⟩, ⟨gnbSoftwareTransferIsProtected.watch⟩, ⟨gnbVerifiesSoftwareFirst.watch⟩, ⟨gnbClearDataIsProtected.watch⟩, ⟨gnbClearDataIsInTheSecureEnvironment.watch⟩, ⟨gnbKeysStayInTheSecureEnvironment.watch⟩, ⟨secureEnvironmentSupports.watch⟩, ⟨secureEnvironmentKeepsItsIntegrity.watch⟩, ⟨secureEnvironmentIsClosed.watch⟩, ⟨f1SupportsProtection.watch⟩, ⟨f1ManagementIsProtected.watch⟩, ⟨f1SignallingIsApartFromUserPlane.watch⟩, ⟨e1IsProtected.watch⟩, ⟨ngEnbSupportsIntegrity.watch⟩]
  scenario := securityCourse 1 gnbSupportsCiphering.respected ++
    securityCourse 2 gnbSupportsIntegrity.respected ++
    securityCourse 3 gnbFollowsThePolicy.respected ++
    securityCourse 4 gnbActivatesNothingAgainstThePolicy.respected ++
    securityCourse 5 nullIntegrityIsDisabled.respected ++
    securityCourse 6 gnbAuthenticatesItsManagement.respected ++
    securityCourse 7 gnbSupportsEnrolment.respected ++
    securityCourse 8 gnbManagementTrafficIsProtected.respected ++
    securityCourse 9 gnbSupportsAssociations.respected ++
    securityCourse 10 gnbAssociationsAreMutual.respected ++
    securityCourse 11 gnbRefusesUnauthorisedChange.respected ++
    securityCourse 12 gnbUsesAuthorisedSoftware.respected ++
    securityCourse 13 gnbBootsSecurely.respected ++
    securityCourse 14 gnbSoftwareTransferIsProtected.respected ++
    securityCourse 15 gnbVerifiesSoftwareFirst.respected ++
    securityCourse 16 gnbClearDataIsProtected.respected ++
    securityCourse 17 gnbClearDataIsInTheSecureEnvironment.respected ++
    securityCourse 18 gnbKeysStayInTheSecureEnvironment.respected ++
    securityCourse 19 secureEnvironmentSupports.respected ++
    securityCourse 20 secureEnvironmentKeepsItsIntegrity.respected ++
    securityCourse 21 secureEnvironmentIsClosed.respected ++
    securityCourse 22 f1SupportsProtection.respected ++
    securityCourse 23 f1ManagementIsProtected.respected ++
    securityCourse 24 f1SignallingIsApartFromUserPlane.respected ++
    securityCourse 25 e1IsProtected.respected ++
    securityCourse 26 ngEnbSupportsIntegrity.respected
  together := Or.inr (by decide +kernel)

def coreSubject : Subject where
  title := "5G security: AMF, SEAF, UDM, AUSF and UDR (33.501 5.5 to 5.8b)"
  members := [⟨amfSupportsNasProtection.watch⟩, ⟨amfSupportsPrivacy.watch⟩, ⟨serviceIsDeniedWithoutSupiConfirmation.watch⟩, ⟨seafSupportsSuci.watch⟩, ⟨longTermKeysAreProtected.watch⟩, ⟨longTermKeysDoNotLeave.watch⟩, ⟨sidfIsInTheUdm.watch⟩, ⟨sidfResolvesTheSupi.watch⟩, ⟨homeNetworkKeysAreHeld.watch⟩, ⟨privacyAlgorithmRunsSafely.watch⟩, ⟨ausfHandlesBothAccesses.watch⟩, ⟨supiWaitsForConfirmation.watch⟩, ⟨supiIsGivenOnceConfirmed.watch⟩, ⟨udmLearnsEachResult.watch⟩, ⟨authenticationDataIsGuarded.watch⟩, ⟨onlyTheUdmUpdatesSecurityData.watch⟩]
  scenario := securityCourse 1 amfSupportsNasProtection.respected ++
    securityCourse 2 amfSupportsPrivacy.respected ++
    securityCourse 3 serviceIsDeniedWithoutSupiConfirmation.respected ++
    securityCourse 4 seafSupportsSuci.respected ++
    securityCourse 5 longTermKeysAreProtected.respected ++
    securityCourse 6 longTermKeysDoNotLeave.respected ++
    securityCourse 7 sidfIsInTheUdm.respected ++
    securityCourse 8 sidfResolvesTheSupi.respected ++
    securityCourse 9 homeNetworkKeysAreHeld.respected ++
    securityCourse 10 privacyAlgorithmRunsSafely.respected ++
    securityCourse 11 ausfHandlesBothAccesses.respected ++
    securityCourse 12 supiWaitsForConfirmation.respected ++
    securityCourse 13 supiIsGivenOnceConfirmed.respected ++
    securityCourse 14 udmLearnsEachResult.respected ++
    securityCourse 15 authenticationDataIsGuarded.respected ++
    securityCourse 16 onlyTheUdmUpdatesSecurityData.respected
  together := Or.inr (by decide +kernel)

def sbaSubject : Subject where
  title := "5G security: the service-based architecture (33.501 5.9.1, 5.9.2, 5.13)"
  members := [⟨trustBoundariesAreProtected.watch⟩, ⟨discoveryIsProtected.watch⟩, ⟨nrfControlsItsRequests.watch⟩, ⟨directCommunicationIsMutual.watch⟩, ⟨nfValidatesMessages.watch⟩, ⟨invalidMessageIsRefused.watch⟩, ⟨nrfIsTheAuthorisationServer.watch⟩, ⟨nrfAnswersDiscovery.watch⟩, ⟨nrfAndNfAuthenticateEachOther.watch⟩, ⟨nrfMayHelpNfs.watch⟩, ⟨nefProtectsItsInterface.watch⟩, ⟨nefKeepsInternalInformation.watch⟩, ⟨scpIsAuthenticated.watch⟩, ⟨scpTrafficIsProtected.watch⟩, ⟨colocationMaySuffice.watch⟩, ⟨colocationOnlyWhenItHolds.watch⟩, ⟨scpProtectsItsInside.watch⟩, ⟨scpAddsTheNetworkId.watch⟩, ⟨nssaafSupports.watch⟩, ⟨nssaafHandlesSliceAuthentication.watch⟩, ⟨nssaafTranslates.watch⟩]
  scenario := securityCourse 1 trustBoundariesAreProtected.respected ++
    securityCourse 2 discoveryIsProtected.respected ++
    securityCourse 3 nrfControlsItsRequests.respected ++
    securityCourse 4 directCommunicationIsMutual.respected ++
    securityCourse 5 nfValidatesMessages.respected ++
    securityCourse 6 invalidMessageIsRefused.respected ++
    securityCourse 7 nrfIsTheAuthorisationServer.respected ++
    securityCourse 8 nrfAnswersDiscovery.respected ++
    securityCourse 9 nrfAndNfAuthenticateEachOther.respected ++
    securityCourse 10 nrfMayHelpNfs.respected ++
    securityCourse 11 nefProtectsItsInterface.respected ++
    securityCourse 12 nefKeepsInternalInformation.respected ++
    securityCourse 13 scpIsAuthenticated.respected ++
    securityCourse 14 scpTrafficIsProtected.respected ++
    securityCourse 15 colocationMaySuffice.respected ++
    securityCourse 16 colocationOnlyWhenItHolds.respected ++
    securityCourse 17 scpProtectsItsInside.respected ++
    securityCourse 18 scpAddsTheNetworkId.respected ++
    securityCourse 19 nssaafSupports.respected ++
    securityCourse 20 nssaafHandlesSliceAuthentication.respected ++
    securityCourse 21 nssaafTranslates.respected
  together := Or.inr (by decide +kernel)

def seppSupportSubject : Subject where
  title := "5G security: what a SEPP supports (33.501 5.9.3.1 to 5.9.3.2a)"
  members := [⟨interconnectionIsCovered.watch⟩, ⟨protectedElementsAreNotChanged.watch⟩, ⟨seppStandsAtTheEdge.watch⟩, ⟨seppSupports.watch⟩, ⟨seppDefendsItself.watch⟩, ⟨olderSeppMaySupportHubs.watch⟩, ⟨seppMaySendErrorsToHubs.watch⟩, ⟨hubErrorsAreSupported.watch⟩, ⟨seppHandlesIntermediaryErrors.watch⟩, ⟨hubMayReject.watch⟩]
  scenario := securityCourse 1 interconnectionIsCovered.respected ++
    securityCourse 2 protectedElementsAreNotChanged.respected ++
    securityCourse 3 seppStandsAtTheEdge.respected ++
    securityCourse 4 seppSupports.respected ++
    securityCourse 5 seppDefendsItself.respected ++
    securityCourse 6 olderSeppMaySupportHubs.respected ++
    securityCourse 7 seppMaySendErrorsToHubs.respected ++
    securityCourse 8 hubErrorsAreSupported.respected ++
    securityCourse 9 seppHandlesIntermediaryErrors.respected ++
    securityCourse 10 hubMayReject.respected
  together := Or.inr (by decide +kernel)

def seppSubject : Subject where
  title := "5G security: what a SEPP does on N32 (33.501 5.9.3.2 to 5.9.3.5)"
  members := [⟨seppConnectsToItsPeer.watch⟩, ⟨seppIsANonTransparentProxy.watch⟩, ⟨upToTwoIntermediaries.watch⟩, ⟨noThirdIntermediary.watch⟩, ⟨malformedN32IsDiscarded.watch⟩, ⟨movedBlockIndexIsRejected.watch⟩, ⟨blockIndexFromAnNfIsRejected.watch⟩, ⟨oneConnectionForOneNetwork.watch⟩, ⟨oneConnectionPerPair.watch⟩, ⟨errorsMayBeOriginated.watch⟩, ⟨hubErrorNeedsThePolicy.watch⟩, ⟨errorOriginIsIdentifiable.watch⟩, ⟨sendingSeppComparesTheHeader.watch⟩, ⟨foreignHeaderIsDiscarded.watch⟩, ⟨foreignHeaderIsNotForwarded.watch⟩, ⟨ownHeaderIsForwarded.watch⟩, ⟨missingHeaderIsAdded.watch⟩, ⟨addedHeaderHasTheOnlyId.watch⟩, ⟨receivingSeppVerifiesTheHeader.watch⟩, ⟨wrongHeaderIsDiscarded.watch⟩, ⟨wrongHeaderIsNotForwarded.watch⟩, ⟨rightHeaderIsForwarded.watch⟩, ⟨n32cNamesBothNetworks.watch⟩, ⟨hubMayUseServiceMessages.watch⟩, ⟨hubUsesTheServiceOperation.watch⟩, ⟨seppTreatsHubMessagesAlike.watch⟩, ⟨n32fAttributesHaveIntegrity.watch⟩, ⟨sensitiveAttributesAreCiphered.watch⟩, ⟨supiIsCipheredOnN32f.watch⟩, ⟨ipupsForwardsActiveSessionsOnly.watch⟩, ⟨ipupsDiscardsTheRest.watch⟩, ⟨nfNamesItsNetwork.watch⟩, ⟨nfNamesTheNetworkItActsFor.watch⟩]
  scenario := securityCourse 1 seppConnectsToItsPeer.respected ++
    securityCourse 2 seppIsANonTransparentProxy.respected ++
    securityCourse 3 upToTwoIntermediaries.respected ++
    securityCourse 4 noThirdIntermediary.respected ++
    securityCourse 5 malformedN32IsDiscarded.respected ++
    securityCourse 6 movedBlockIndexIsRejected.respected ++
    securityCourse 7 blockIndexFromAnNfIsRejected.respected ++
    securityCourse 8 oneConnectionForOneNetwork.respected ++
    securityCourse 9 oneConnectionPerPair.respected ++
    securityCourse 10 errorsMayBeOriginated.respected ++
    securityCourse 11 hubErrorNeedsThePolicy.respected ++
    securityCourse 12 errorOriginIsIdentifiable.respected ++
    securityCourse 13 sendingSeppComparesTheHeader.respected ++
    securityCourse 14 foreignHeaderIsDiscarded.respected ++
    securityCourse 15 foreignHeaderIsNotForwarded.respected ++
    securityCourse 16 ownHeaderIsForwarded.respected ++
    securityCourse 17 missingHeaderIsAdded.respected ++
    securityCourse 18 addedHeaderHasTheOnlyId.respected ++
    securityCourse 19 receivingSeppVerifiesTheHeader.respected ++
    securityCourse 20 wrongHeaderIsDiscarded.respected ++
    securityCourse 21 wrongHeaderIsNotForwarded.respected ++
    securityCourse 22 rightHeaderIsForwarded.respected ++
    securityCourse 23 n32cNamesBothNetworks.respected ++
    securityCourse 24 hubMayUseServiceMessages.respected ++
    securityCourse 25 hubUsesTheServiceOperation.respected ++
    securityCourse 26 seppTreatsHubMessagesAlike.respected ++
    securityCourse 27 n32fAttributesHaveIntegrity.respected ++
    securityCourse 28 sensitiveAttributesAreCiphered.respected ++
    securityCourse 29 supiIsCipheredOnN32f.respected ++
    securityCourse 30 ipupsForwardsActiveSessionsOnly.respected ++
    securityCourse 31 ipupsDiscardsTheRest.respected ++
    securityCourse 32 nfNamesItsNetwork.respected ++
    securityCourse 33 nfNamesTheNetworkItActsFor.respected
  together := Or.inr (by decide +kernel)

def monitoringSubject : Subject where
  title := "5G security: monitoring of signalling (33.501 5.9.4)"
  members := [⟨monitoringConfigurationIsProtected.watch⟩, ⟨monitoringStreamIsProtected.watch⟩, ⟨monitoringStreamIsSafe.watch⟩, ⟨storedKeysAreNotMonitored.watch⟩, ⟨monitoredKeysAreMasked.watch⟩]
  scenario := securityCourse 1 monitoringConfigurationIsProtected.respected ++
    securityCourse 2 monitoringStreamIsProtected.respected ++
    securityCourse 3 monitoringStreamIsSafe.respected ++
    securityCourse 4 storedKeysAreNotMonitored.respected ++
    securityCourse 5 monitoredKeysAreMasked.respected
  together := Or.inr (by decide +kernel)

def frameworkSubject : Subject where
  title := "5G security: framework of the authentication (33.501 6.0 and 6.1.1)"
  members := [⟨securityFollowsTheCoreNetwork.watch⟩, ⟨securityIsNotOfTheOtherCore.watch⟩, ⟨bothMethodsAreSupported.watch⟩, ⟨usimIsOnAUicc.watch⟩, ⟨uiccMayBeRemovable.watch⟩, ⟨ausfMayStoreKausf.watch⟩, ⟨kausfIsNotStoredAgainstThePolicy.watch⟩, ⟨oneAuthenticationServesSeveralContexts.watch⟩, ⟨eapRolesAreKept.watch⟩, ⟨anchorKeyIsBoundToTheServingNetwork.watch⟩, ⟨servingNetworkNameIsBuilt.watch⟩, ⟨snIdHasItsFormat.watch⟩]
  scenario := securityCourse 1 securityFollowsTheCoreNetwork.respected ++
    securityCourse 2 securityIsNotOfTheOtherCore.respected ++
    securityCourse 3 bothMethodsAreSupported.respected ++
    securityCourse 4 usimIsOnAUicc.respected ++
    securityCourse 5 uiccMayBeRemovable.respected ++
    securityCourse 6 ausfMayStoreKausf.respected ++
    securityCourse 7 kausfIsNotStoredAgainstThePolicy.respected ++
    securityCourse 8 oneAuthenticationServesSeveralContexts.respected ++
    securityCourse 9 eapRolesAreKept.respected ++
    securityCourse 10 anchorKeyIsBoundToTheServingNetwork.respected ++
    securityCourse 11 servingNetworkNameIsBuilt.respected ++
    securityCourse 12 snIdHasItsFormat.respected
  together := Or.inr (by decide +kernel)

def startSubject : Subject where
  title := "5G security: start of the authentication (33.501 6.1.2)"
  members := [⟨seafMayStartAuthentication.watch⟩, ⟨ueRegistersWithoutItsSupi.watch⟩, ⟨seafCallsTheAusf.watch⟩, ⟨seafGivesTheRightIdentity.watch⟩, ⟨seafGivesOneIdentity.watch⟩, ⟨seafMayTellDisasterRoaming.watch⟩, ⟨seafTellsNoOtherDisasterRoaming.watch⟩, ⟨ausfChecksTheServingNetwork.watch⟩, ⟨ausfMayRelyOnTheName.watch⟩, ⟨ausfDoesNotRelyOnTheNameAlone.watch⟩, ⟨ausfStoresTheName.watch⟩, ⟨unentitledNetworkIsTold.watch⟩, ⟨entitledNetworkIsNotRefused.watch⟩, ⟨ausfChecksDisasterRoaming.watch⟩, ⟨ausfStopsForbiddenDisasterRoaming.watch⟩, ⟨ausfAsksTheUdmCompletely.watch⟩, ⟨ausfAddsNoDisasterRoaming.watch⟩, ⟨udmFindsTheSupi.watch⟩, ⟨udmChoosesTheMethod.watch⟩, ⟨udmChecksDisasterRoaming.watch⟩, ⟨udmStopsForbiddenDisasterRoaming.watch⟩]
  scenario := securityCourse 1 seafMayStartAuthentication.respected ++
    securityCourse 2 ueRegistersWithoutItsSupi.respected ++
    securityCourse 3 seafCallsTheAusf.respected ++
    securityCourse 4 seafGivesTheRightIdentity.respected ++
    securityCourse 5 seafGivesOneIdentity.respected ++
    securityCourse 6 seafMayTellDisasterRoaming.respected ++
    securityCourse 7 seafTellsNoOtherDisasterRoaming.respected ++
    securityCourse 8 ausfChecksTheServingNetwork.respected ++
    securityCourse 9 ausfMayRelyOnTheName.respected ++
    securityCourse 10 ausfDoesNotRelyOnTheNameAlone.respected ++
    securityCourse 11 ausfStoresTheName.respected ++
    securityCourse 12 unentitledNetworkIsTold.respected ++
    securityCourse 13 entitledNetworkIsNotRefused.respected ++
    securityCourse 14 ausfChecksDisasterRoaming.respected ++
    securityCourse 15 ausfStopsForbiddenDisasterRoaming.respected ++
    securityCourse 16 ausfAsksTheUdmCompletely.respected ++
    securityCourse 17 ausfAddsNoDisasterRoaming.respected ++
    securityCourse 18 udmFindsTheSupi.respected ++
    securityCourse 19 udmChoosesTheMethod.respected ++
    securityCourse 20 udmChecksDisasterRoaming.respected ++
    securityCourse 21 udmStopsForbiddenDisasterRoaming.respected
  together := Or.inr (by decide +kernel)

def homeAuthenticationSubject : Subject where
  title := "5G security: the home network in an authentication (33.501 6.1.3)"
  members := [⟨vectorHasTheSeparationBit.watch⟩, ⟨eapVectorIsTransformed.watch⟩, ⟨homeEnvironmentVectorIsMade.watch⟩, ⟨udmGivesTheSupi.watch⟩, ⟨udmTellsAkma.watch⟩, ⟨udmResynchronises.watch⟩, ⟨ausfSendsTheChallenge.watch⟩, ⟨ausfMakesTheServingVector.watch⟩, ⟨ausfHoldsKseafBack.watch⟩, ⟨notificationsMayBeExchanged.watch⟩, ⟨ausfComparesTheResponses.watch⟩, ⟨ausfMayCheckExpiry.watch⟩, ⟨equalResponsesMeanSuccess.watch⟩, ⟨equalResponsesMeanNoFailure.watch⟩, ⟨unequalResponsesMeanNoSuccess.watch⟩, ⟨ausfReturnsAnError.watch⟩, ⟨ausfReportsToTheUdm.watch⟩, ⟨ausfEndsEap.watch⟩, ⟨ausfTellsTheResult.watch⟩, ⟨successGivesKseaf.watch⟩, ⟨failureGivesNoKseaf.watch⟩, ⟨ausfPassesResynchronisation.watch⟩]
  scenario := securityCourse 1 vectorHasTheSeparationBit.respected ++
    securityCourse 2 eapVectorIsTransformed.respected ++
    securityCourse 3 homeEnvironmentVectorIsMade.respected ++
    securityCourse 4 udmGivesTheSupi.respected ++
    securityCourse 5 udmTellsAkma.respected ++
    securityCourse 6 udmResynchronises.respected ++
    securityCourse 7 ausfSendsTheChallenge.respected ++
    securityCourse 8 ausfMakesTheServingVector.respected ++
    securityCourse 9 ausfHoldsKseafBack.respected ++
    securityCourse 10 notificationsMayBeExchanged.respected ++
    securityCourse 11 ausfComparesTheResponses.respected ++
    securityCourse 12 ausfMayCheckExpiry.respected ++
    securityCourse 13 equalResponsesMeanSuccess.respected ++
    securityCourse 14 equalResponsesMeanNoFailure.respected ++
    securityCourse 15 unequalResponsesMeanNoSuccess.respected ++
    securityCourse 16 ausfReturnsAnError.respected ++
    securityCourse 17 ausfReportsToTheUdm.respected ++
    securityCourse 18 ausfEndsEap.respected ++
    securityCourse 19 ausfTellsTheResult.respected ++
    securityCourse 20 successGivesKseaf.respected ++
    securityCourse 21 failureGivesNoKseaf.respected ++
    securityCourse 22 ausfPassesResynchronisation.respected
  together := Or.inr (by decide +kernel)

def servingAuthenticationSubject : Subject where
  title := "5G security: the serving network in an authentication (33.501 6.1.3)"
  members := [⟨challengeIsComplete.watch⟩, ⟨challengeGivesRandAndAutn.watch⟩, ⟨abbaIsZero.watch⟩, ⟨eapSuccessIsComplete.watch⟩, ⟨eapIsPassedUnchanged.watch⟩, ⟨eapParametersAreKept.watch⟩, ⟨seafChecksTheResponse.watch⟩, ⟨seafDoesNotMistakeTheResponse.watch⟩, ⟨seafForwardsTheResponse.watch⟩, ⟨silentUeIsAFailure.watch⟩, ⟨seafMakesKamf.watch⟩, ⟨failureGivesNoKamf.watch⟩, ⟨securityModeFollowsSuccess.watch⟩, ⟨kamfWaitsForTheSupi.watch⟩, ⟨noServiceBeforeTheSupi.watch⟩, ⟨failureIsAnswered.watch⟩, ⟨rejectionNeedsAFailure.watch⟩, ⟨anotherAttemptMayFollow.watch⟩, ⟨missingResultIsAnswered.watch⟩, ⟨failureMayBringANewAuthentication.watch⟩, ⟨synchronisationFailureGoesToTheAusf.watch⟩, ⟨unsolicitedFailureIsIgnored.watch⟩, ⟨seafWaitsForTheNewVector.watch⟩]
  scenario := securityCourse 1 challengeIsComplete.respected ++
    securityCourse 2 challengeGivesRandAndAutn.respected ++
    securityCourse 3 abbaIsZero.respected ++
    securityCourse 4 eapSuccessIsComplete.respected ++
    securityCourse 5 eapIsPassedUnchanged.respected ++
    securityCourse 6 eapParametersAreKept.respected ++
    securityCourse 7 seafChecksTheResponse.respected ++
    securityCourse 8 seafDoesNotMistakeTheResponse.respected ++
    securityCourse 9 seafForwardsTheResponse.respected ++
    securityCourse 10 silentUeIsAFailure.respected ++
    securityCourse 11 seafMakesKamf.respected ++
    securityCourse 12 failureGivesNoKamf.respected ++
    securityCourse 13 securityModeFollowsSuccess.respected ++
    securityCourse 14 kamfWaitsForTheSupi.respected ++
    securityCourse 15 noServiceBeforeTheSupi.respected ++
    securityCourse 16 failureIsAnswered.respected ++
    securityCourse 17 rejectionNeedsAFailure.respected ++
    securityCourse 18 anotherAttemptMayFollow.respected ++
    securityCourse 19 missingResultIsAnswered.respected ++
    securityCourse 20 failureMayBringANewAuthentication.respected ++
    securityCourse 21 synchronisationFailureGoesToTheAusf.respected ++
    securityCourse 22 unsolicitedFailureIsIgnored.respected ++
    securityCourse 23 seafWaitsForTheNewVector.respected
  together := Or.inr (by decide +kernel)

def ueAuthenticationSubject : Subject where
  title := "5G security: the UE in an authentication (33.501 6.1.3)"
  members := [⟨meAsksTheUsim.watch⟩, ⟨usimAnswersTheMe.watch⟩, ⟨usimGivesNothingOnFailure.watch⟩, ⟨usimTellsTheFailure.watch⟩, ⟨meDerivesAfterTheChallenge.watch⟩, ⟨gprsKeyIsIgnored.watch⟩, ⟨ueReturnsResStar.watch⟩, ⟨ueReturnsTheEapResponse.watch⟩, ⟨meTellsTheFailure.watch⟩, ⟨meFollowsEapOnFailure.watch⟩, ⟨ueDerivesOnEapSuccess.watch⟩, ⟨securityModeMeansSuccess.watch⟩]
  scenario := securityCourse 1 meAsksTheUsim.respected ++
    securityCourse 2 usimAnswersTheMe.respected ++
    securityCourse 3 usimGivesNothingOnFailure.respected ++
    securityCourse 4 usimTellsTheFailure.respected ++
    securityCourse 5 meDerivesAfterTheChallenge.respected ++
    securityCourse 6 gprsKeyIsIgnored.respected ++
    securityCourse 7 ueReturnsResStar.respected ++
    securityCourse 8 ueReturnsTheEapResponse.respected ++
    securityCourse 9 meTellsTheFailure.respected ++
    securityCourse 10 meFollowsEapOnFailure.respected ++
    securityCourse 11 ueDerivesOnEapSuccess.respected ++
    securityCourse 12 securityModeMeansSuccess.respected
  together := Or.inr (by decide +kernel)

def homeControlSubject : Subject where
  title := "5G security: the result of an authentication in the home network (33.501 6.1.4)"
  members := [⟨resultIsConfirmedToTheUdm.watch⟩, ⟨udmStoresTheStatus.watch⟩, ⟨udmStoresTheAusf.watch⟩, ⟨udmMayClearTheOldAusf.watch⟩, ⟨udmClearsNoOther.watch⟩, ⟨clearingUsesDeregister.watch⟩, ⟨laterProceduresAreLinked.watch⟩, ⟨udmMayActAgainstFraud.watch⟩]
  scenario := securityCourse 1 resultIsConfirmedToTheUdm.respected ++
    securityCourse 2 udmStoresTheStatus.respected ++
    securityCourse 3 udmStoresTheAusf.respected ++
    securityCourse 4 udmMayClearTheOldAusf.respected ++
    securityCourse 5 udmClearsNoOther.respected ++
    securityCourse 6 clearingUsesDeregister.respected ++
    securityCourse 7 laterProceduresAreLinked.respected ++
    securityCourse 8 udmMayActAgainstFraud.respected
  together := Or.inr (by decide +kernel)

def homeTriggerSubject : Subject where
  title := "5G security: authentication that the home network triggers (33.501 6.1.5)"
  members := [⟨homeTriggerIsOptional.watch⟩, ⟨amfGivesACallback.watch⟩, ⟨udmMayTrigger.watch⟩, ⟨udmDoesNotTriggerTwice.watch⟩, ⟨udmNotifiesTheAmf.watch⟩, ⟨udmSelectsOneAmf.watch⟩, ⟨udmDoesNotNotifyTwo.watch⟩, ⟨nfMayAskForAuthentication.watch⟩, ⟨udmMayAcknowledge.watch⟩, ⟨amfDecides.watch⟩, ⟨amfAnswersTheNotification.watch⟩, ⟨amfAnswersTheTruth.watch⟩, ⟨amfStartsTheAuthentication.watch⟩, ⟨pendingFlagIsSet.watch⟩, ⟨pendingFlagIsNotSetOtherwise.watch⟩, ⟨udmMayTryTheOtherAmf.watch⟩, ⟨udmTriesNoAbsentAmf.watch⟩, ⟨pendingFlagIsChecked.watch⟩, ⟨pendingFlagIsReset.watch⟩, ⟨udmMayGoOn.watch⟩]
  scenario := securityCourse 1 homeTriggerIsOptional.respected ++
    securityCourse 2 amfGivesACallback.respected ++
    securityCourse 3 udmMayTrigger.respected ++
    securityCourse 4 udmDoesNotTriggerTwice.respected ++
    securityCourse 5 udmNotifiesTheAmf.respected ++
    securityCourse 6 udmSelectsOneAmf.respected ++
    securityCourse 7 udmDoesNotNotifyTwo.respected ++
    securityCourse 8 nfMayAskForAuthentication.respected ++
    securityCourse 9 udmMayAcknowledge.respected ++
    securityCourse 10 amfDecides.respected ++
    securityCourse 11 amfAnswersTheNotification.respected ++
    securityCourse 12 amfAnswersTheTruth.respected ++
    securityCourse 13 amfStartsTheAuthentication.respected ++
    securityCourse 14 pendingFlagIsSet.respected ++
    securityCourse 15 pendingFlagIsNotSetOtherwise.respected ++
    securityCourse 16 udmMayTryTheOtherAmf.respected ++
    securityCourse 17 udmTriesNoAbsentAmf.respected ++
    securityCourse 18 pendingFlagIsChecked.respected ++
    securityCourse 19 pendingFlagIsReset.respected ++
    securityCourse 20 udmMayGoOn.respected
  together := Or.inr (by decide +kernel)

def homeKeysSubject : Subject where
  title := "5G security: keys of the home network and of the authentication (33.501 6.2)"
  members := [⟨homeKeysAreDerived.watch⟩, ⟨longTermKeyIsProcessedSafely.watch⟩, ⟨longTermKeyHasItsLength.watch⟩, ⟨longTermKeyIsTheSame.watch⟩, ⟨homeNetworkPrivateKeyIsHeld.watch⟩, ⟨latestKausfIsStored.watch⟩, ⟨failedKausfIsNotStored.watch⟩]
  scenario := securityCourse 1 homeKeysAreDerived.respected ++
    securityCourse 2 longTermKeyIsProcessedSafely.respected ++
    securityCourse 3 longTermKeyHasItsLength.respected ++
    securityCourse 4 longTermKeyIsTheSame.respected ++
    securityCourse 5 homeNetworkPrivateKeyIsHeld.respected ++
    securityCourse 6 latestKausfIsStored.respected ++
    securityCourse 7 failedKausfIsNotStored.respected
  together := Or.inr (by decide +kernel)

def servingKeysSubject : Subject where
  title := "5G security: keys of the serving network (33.501 6.2)"
  members := [⟨kseafStaysInTheSeaf.watch⟩, ⟨kseafIsDeleted.watch⟩, ⟨kamfIsDerivedAtOnce.watch⟩, ⟨kamfIsRenewedForTransfer.watch⟩, ⟨kamfIsNotRenewedAgainstThePolicy.watch⟩, ⟨receivedKamfIsUsed.watch⟩, ⟨amfDerivesNasKeys.watch⟩, ⟨amfDerivesAccessKeys.watch⟩, ⟨nhMayGoToAnotherAmf.watch⟩, ⟨ranDerivesItsKeys.watch⟩, ⟨gnbDerivesTrafficKeys.watch⟩, ⟨n3iwfUsesItsKey.watch⟩, ⟨n3iwfKeyStays.watch⟩, ⟨eachKeyHasOneUse.watch⟩]
  scenario := securityCourse 1 kseafStaysInTheSeaf.respected ++
    securityCourse 2 kseafIsDeleted.respected ++
    securityCourse 3 kamfIsDerivedAtOnce.respected ++
    securityCourse 4 kamfIsRenewedForTransfer.respected ++
    securityCourse 5 kamfIsNotRenewedAgainstThePolicy.respected ++
    securityCourse 6 receivedKamfIsUsed.respected ++
    securityCourse 7 amfDerivesNasKeys.respected ++
    securityCourse 8 amfDerivesAccessKeys.respected ++
    securityCourse 9 nhMayGoToAnotherAmf.respected ++
    securityCourse 10 ranDerivesItsKeys.respected ++
    securityCourse 11 gnbDerivesTrafficKeys.respected ++
    securityCourse 12 n3iwfUsesItsKey.respected ++
    securityCourse 13 n3iwfKeyStays.respected ++
    securityCourse 14 eachKeyHasOneUse.respected
  together := Or.inr (by decide +kernel)

def ueKeysSubject : Subject where
  title := "5G security: keys in the UE (33.501 6.2)"
  members := [⟨usimGivesKeyMaterial.watch⟩, ⟨meDerivesAuthenticationKeys.watch⟩, ⟨meDerivesFurtherKeys.watch⟩, ⟨furtherDerivationsMatch.watch⟩, ⟨ueStoresTheLatestKausf.watch⟩, ⟨keysAreStoredInTheRightPlace.watch⟩, ⟨keysAreNotStoredElsewhere.watch⟩, ⟨kausfIsStoredAtTheRightMoment.watch⟩, ⟨kausfIsNotStoredBefore.watch⟩, ⟨usimStoresTheHomeKey.watch⟩, ⟨contextsAreDeletedWithTheUsim.watch⟩, ⟨oldUsimKeysMayBeDeleted.watch⟩]
  scenario := securityCourse 1 usimGivesKeyMaterial.respected ++
    securityCourse 2 meDerivesAuthenticationKeys.respected ++
    securityCourse 3 meDerivesFurtherKeys.respected ++
    securityCourse 4 furtherDerivationsMatch.respected ++
    securityCourse 5 ueStoresTheLatestKausf.respected ++
    securityCourse 6 keysAreStoredInTheRightPlace.respected ++
    securityCourse 7 keysAreNotStoredElsewhere.respected ++
    securityCourse 8 kausfIsStoredAtTheRightMoment.respected ++
    securityCourse 9 kausfIsNotStoredBefore.respected ++
    securityCourse 10 usimStoresTheHomeKey.respected ++
    securityCourse 11 contextsAreDeletedWithTheUsim.respected ++
    securityCourse 12 oldUsimKeysMayBeDeleted.respected
  together := Or.inr (by decide +kernel)

def keyLifeSubject : Subject where
  title := "5G security: setting, naming and life of the keys (33.501 6.2.3)"
  members := [⟨keysMaySetWhenTheNetworkWishes.watch⟩, ⟨newKamfIsPartial.watch⟩, ⟨keysAreTakenIntoUseByTheirProcedure.watch⟩, ⟨n3iwfKeyIsStored.watch⟩, ⟨kamfIsNamedByItsNgksi.watch⟩, ⟨nativeNgksiComesFromTheSeaf.watch⟩, ⟨mappedNgksiIsGenerated.watch⟩, ⟨ngksiShowsItsType.watch⟩, ⟨noKeyIsNamed111.watch⟩, ⟨value111NamesNoKey.watch⟩, ⟨value111MayBringAnAuthentication.watch⟩, ⟨nccCountsTheNextHops.watch⟩, ⟨kausfAndKseafComeFromAuthentication.watch⟩, ⟨kamfIsCreated.watch⟩, ⟨nasKeysComeWithSecurityMode.watch⟩, ⟨n3iwfKeyExpires.watch⟩, ⟨ranKeysAreRenewed.watch⟩]
  scenario := securityCourse 1 keysMaySetWhenTheNetworkWishes.respected ++
    securityCourse 2 newKamfIsPartial.respected ++
    securityCourse 3 keysAreTakenIntoUseByTheirProcedure.respected ++
    securityCourse 4 n3iwfKeyIsStored.respected ++
    securityCourse 5 kamfIsNamedByItsNgksi.respected ++
    securityCourse 6 nativeNgksiComesFromTheSeaf.respected ++
    securityCourse 7 mappedNgksiIsGenerated.respected ++
    securityCourse 8 ngksiShowsItsType.respected ++
    securityCourse 9 noKeyIsNamed111.respected ++
    securityCourse 10 value111NamesNoKey.respected ++
    securityCourse 11 value111MayBringAnAuthentication.respected ++
    securityCourse 12 nccCountsTheNextHops.respected ++
    securityCourse 13 kausfAndKseafComeFromAuthentication.respected ++
    securityCourse 14 kamfIsCreated.respected ++
    securityCourse 15 nasKeysComeWithSecurityMode.respected ++
    securityCourse 16 n3iwfKeyExpires.respected ++
    securityCourse 17 ranKeysAreRenewed.respected
  together := Or.inr (by decide +kernel)

def distributionSubject : Subject where
  title := "5G security: identities and security data between networks (33.501 6.3.1)"
  members := [⟨supiMayBeTransmitted.watch⟩, ⟨otherSupiStaysOutOfEps.watch⟩, ⟨contextMayBeTransmitted.watch⟩, ⟨contextNeedsThePolicy.watch⟩, ⟨vectorsAndOldContextsStay.watch⟩, ⟨vectorsStayInTheirSeaf.watch⟩, ⟨fiveGSecurityStaysOutOfEps.watch⟩, ⟨epsVectorsStayInEps.watch⟩, ⟨receivedVectorsAreDropped.watch⟩, ⟨receivedVectorsAreNotProcessed.watch⟩, ⟨oldEntityDeletes.watch⟩]
  scenario := securityCourse 1 supiMayBeTransmitted.respected ++
    securityCourse 2 otherSupiStaysOutOfEps.respected ++
    securityCourse 3 contextMayBeTransmitted.respected ++
    securityCourse 4 contextNeedsThePolicy.respected ++
    securityCourse 5 vectorsAndOldContextsStay.respected ++
    securityCourse 6 vectorsStayInTheirSeaf.respected ++
    securityCourse 7 fiveGSecurityStaysOutOfEps.respected ++
    securityCourse 8 epsVectorsStayInEps.respected ++
    securityCourse 9 receivedVectorsAreDropped.respected ++
    securityCourse 10 receivedVectorsAreNotProcessed.respected ++
    securityCourse 11 oldEntityDeletes.respected
  together := Or.inr (by decide +kernel)

def doubleRegistrationSubject : Subject where
  title := "5G security: registration over two accesses (33.501 6.3.2)"
  members := [⟨twoNetworksHaveTwoContexts.watch⟩, ⟨twoContextsAreStored.watch⟩, ⟨latestKausfIsUsed.watch⟩, ⟨homeNetworkKeepsKausf.watch⟩, ⟨twoConnectionsAreMade.watch⟩, ⟨amfChecksAuthentication.watch⟩, ⟨amfMaySkipAuthentication.watch⟩, ⟨amfNeedsAContextToSkip.watch⟩, ⟨commonContextIsUsed.watch⟩, ⟨storedCountsAreUsed.watch⟩, ⟨newCountsAreZero.watch⟩, ⟨storedCountsAreNotReset.watch⟩, ⟨commonContextIsEstablished.watch⟩]
  scenario := securityCourse 1 twoNetworksHaveTwoContexts.respected ++
    securityCourse 2 twoContextsAreStored.respected ++
    securityCourse 3 latestKausfIsUsed.respected ++
    securityCourse 4 homeNetworkKeepsKausf.respected ++
    securityCourse 5 twoConnectionsAreMade.respected ++
    securityCourse 6 amfChecksAuthentication.respected ++
    securityCourse 7 amfMaySkipAuthentication.respected ++
    securityCourse 8 amfNeedsAContextToSkip.respected ++
    securityCourse 9 commonContextIsUsed.respected ++
    securityCourse 10 storedCountsAreUsed.respected ++
    securityCourse 11 newCountsAreZero.respected ++
    securityCourse 12 storedCountsAreNotReset.respected ++
    securityCourse 13 commonContextIsEstablished.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
