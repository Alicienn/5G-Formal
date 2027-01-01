import FiveG.Security.SliceAuthorization
import FiveG.Security.ExposedInterfaces
import FiveG.Security.ExtensibleAuthentication
import FiveG.Security.ServiceOperations
import FiveG.Security.SchemesAndAlgorithms

/-! The rules of 33.501 12, 14 to 18 and annexes B to D put together by subject. In each scenario every rule meets the first case of its table, and is followed: a node for each rule. -/
namespace FiveG.Security

def serviceSubject1 : Subject where
  title := "5G security: slices and their own authentication, after the primary authentication (33.501 16.2)"
  members := [⟨sliceNeedsAnAuthorization.watch⟩, ⟨sliceWaitsForTheAuthentication.watch⟩, ⟨allowedSlicesMayComeAtTheEnd.watch⟩, ⟨ueAsksForSlices.watch⟩, ⟨ongoingSliceIsNotAskedFor.watch⟩, ⟨initialRequestIsAuthenticated.watch⟩, ⟨laterRequestMaySkipIt.watch⟩, ⟨skippingHasItsConditions.watch⟩, ⟨amfLooksWhichSlicesNeedMore.watch⟩, ⟨sliceAuthenticationMayBeOmitted.watch⟩, ⟨amfAcceptsTheRegistration.watch⟩, ⟨ueMayCompleteTheRegistration.watch⟩, ⟨requiredSliceAuthenticationRuns.watch⟩, ⟨ueIsToldTheSliceResults.watch⟩]
  scenario := securityCourse 1 sliceNeedsAnAuthorization.respected ++
    securityCourse 2 sliceWaitsForTheAuthentication.respected ++
    securityCourse 3 allowedSlicesMayComeAtTheEnd.respected ++
    securityCourse 4 ueAsksForSlices.respected ++
    securityCourse 5 ongoingSliceIsNotAskedFor.respected ++
    securityCourse 6 initialRequestIsAuthenticated.respected ++
    securityCourse 7 laterRequestMaySkipIt.respected ++
    securityCourse 8 skippingHasItsConditions.respected ++
    securityCourse 9 amfLooksWhichSlicesNeedMore.respected ++
    securityCourse 10 sliceAuthenticationMayBeOmitted.respected ++
    securityCourse 11 amfAcceptsTheRegistration.respected ++
    securityCourse 12 ueMayCompleteTheRegistration.respected ++
    securityCourse 13 requiredSliceAuthenticationRuns.respected ++
    securityCourse 14 ueIsToldTheSliceResults.respected
  together := Or.inr (by decide +kernel)

def serviceSubject2 : Subject where
  title := "5G security: slices and their own authentication, the authentication for a slice: roles and start (33.501 16.3)"
  members := [⟨sliceAuthenticationUsesEap.watch⟩, ⟨amfIsTheSliceAuthenticator.watch⟩, ⟨nssaafSpeaksAaa.watch⟩, ⟨sliceCredentialsAreOther.watch⟩, ⟨sliceAuthenticationComesSecond.watch⟩, ⟨amfMayStartNssaa.watch⟩, ⟨earlierSliceResultMayBeFound.watch⟩, ⟨secondAccessMaySkipNssaa.watch⟩, ⟨accessIsChosenByPolicy.watch⟩]
  scenario := securityCourse 1 sliceAuthenticationUsesEap.respected ++
    securityCourse 2 amfIsTheSliceAuthenticator.respected ++
    securityCourse 3 nssaafSpeaksAaa.respected ++
    securityCourse 4 sliceCredentialsAreOther.respected ++
    securityCourse 5 sliceAuthenticationComesSecond.respected ++
    securityCourse 6 amfMayStartNssaa.respected ++
    securityCourse 7 earlierSliceResultMayBeFound.respected ++
    securityCourse 8 secondAccessMaySkipNssaa.respected ++
    securityCourse 9 accessIsChosenByPolicy.respected
  together := Or.inr (by decide +kernel)

def serviceSubject3 : Subject where
  title := "5G security: slices and their own authentication, the authentication for a slice: messages (33.501 16.3)"
  members := [⟨amfMayAskForTheEapId.watch⟩, ⟨ueGivesItsEapId.watch⟩, ⟨amfPassesTheEapId.watch⟩, ⟨nssaafRoutesTheEapId.watch⟩, ⟨serverIsToldTheSlice.watch⟩, ⟨serverKeepsTheGpsi.watch⟩, ⟨sliceEapIsExchanged.watch⟩, ⟨serverTellsTheSliceResult.watch⟩, ⟨nssaafTellsTheSliceResult.watch⟩, ⟨amfTellsTheUeTheSliceResult.watch⟩, ⟨sliceResultChangesTheConfiguration.watch⟩, ⟨uncompletedNssaaIsMarked.watch⟩]
  scenario := securityCourse 1 amfMayAskForTheEapId.respected ++
    securityCourse 2 ueGivesItsEapId.respected ++
    securityCourse 3 amfPassesTheEapId.respected ++
    securityCourse 4 nssaafRoutesTheEapId.respected ++
    securityCourse 5 serverIsToldTheSlice.respected ++
    securityCourse 6 serverKeepsTheGpsi.respected ++
    securityCourse 7 sliceEapIsExchanged.respected ++
    securityCourse 8 serverTellsTheSliceResult.respected ++
    securityCourse 9 nssaafTellsTheSliceResult.respected ++
    securityCourse 10 amfTellsTheUeTheSliceResult.respected ++
    securityCourse 11 sliceResultChangesTheConfiguration.respected ++
    securityCourse 12 uncompletedNssaaIsMarked.respected
  together := Or.inr (by decide +kernel)

def serviceSubject4 : Subject where
  title := "5G security: slices and their own authentication, the server asks again or revokes (33.501 16.4, 16.5)"
  members := [⟨serverAsksForTheSliceAgain.watch⟩, ⟨serverMayAskDirectly.watch⟩, ⟨serverRevokesTheSlice.watch⟩, ⟨proxyRelaysTheServer.watch⟩, ⟨nssaafChecksTheServer.watch⟩, ⟨nssaafLooksForTheAmf.watch⟩, ⟨foreignServerIsNotFollowed.watch⟩, ⟨udmNamesTheAmf.watch⟩, ⟨serverIsAnswered.watch⟩, ⟨registeredAmfIsNotified.watch⟩, ⟨procedureStopsWithoutAnAmf.watch⟩, ⟨callbackMayComeFromTheNrf.watch⟩, ⟨amfAcknowledgesTheServer.watch⟩, ⟨usedSliceIsAuthenticatedAgain.watch⟩, ⟨unusedSliceIsForgotten.watch⟩, ⟨revokedSliceIsTakenAway.watch⟩, ⟨defaultSliceMayReplaceIt.watch⟩, ⟨noSliceBringsADeregistration.watch⟩]
  scenario := securityCourse 1 serverAsksForTheSliceAgain.respected ++
    securityCourse 2 serverMayAskDirectly.respected ++
    securityCourse 3 serverRevokesTheSlice.respected ++
    securityCourse 4 proxyRelaysTheServer.respected ++
    securityCourse 5 nssaafChecksTheServer.respected ++
    securityCourse 6 nssaafLooksForTheAmf.respected ++
    securityCourse 7 foreignServerIsNotFollowed.respected ++
    securityCourse 8 udmNamesTheAmf.respected ++
    securityCourse 9 serverIsAnswered.respected ++
    securityCourse 10 registeredAmfIsNotified.respected ++
    securityCourse 11 procedureStopsWithoutAnAmf.respected ++
    securityCourse 12 callbackMayComeFromTheNrf.respected ++
    securityCourse 13 amfAcknowledgesTheServer.respected ++
    securityCourse 14 usedSliceIsAuthenticatedAgain.respected ++
    securityCourse 15 unusedSliceIsForgotten.respected ++
    securityCourse 16 revokedSliceIsTakenAway.respected ++
    securityCourse 17 defaultSliceMayReplaceIt.respected ++
    securityCourse 18 noSliceBringsADeregistration.respected
  together := Or.inr (by decide +kernel)

def serviceSubject5 : Subject where
  title := "5G security: interfaces with the outside, TLS and DTLS on these interfaces (33.501 12.2, 12.3, 15.2, 15.3, 17.2, 17.3)"
  members := [⟨nfsAreExposedByTheNef.watch⟩, ⟨onlyKnownAfsProvideInformation.watch⟩, ⟨exposedInterfacesSupportTls.watch⟩, ⟨exposedInterfacesUseTls.watch⟩, ⟨monitoringDataIsProtectedAtTransport.watch⟩, ⟨exposedInterfacesFollowTheProfiles.watch⟩, ⟨certificatesAuthenticateTheAf.watch⟩, ⟨exposedCertificatesFollowTheProfile.watch⟩, ⟨managementHasTwoKindsOfCredentials.watch⟩, ⟨sharedKeysFollowTheirRfc.watch⟩]
  scenario := securityCourse 1 nfsAreExposedByTheNef.respected ++
    securityCourse 2 onlyKnownAfsProvideInformation.respected ++
    securityCourse 3 exposedInterfacesSupportTls.respected ++
    securityCourse 4 exposedInterfacesUseTls.respected ++
    securityCourse 5 monitoringDataIsProtectedAtTransport.respected ++
    securityCourse 6 exposedInterfacesFollowTheProfiles.respected ++
    securityCourse 7 certificatesAuthenticateTheAf.respected ++
    securityCourse 8 exposedCertificatesFollowTheProfile.respected ++
    securityCourse 9 managementHasTwoKindsOfCredentials.respected ++
    securityCourse 10 sharedKeysFollowTheirRfc.respected
  together := Or.inr (by decide +kernel)

def serviceSubject6 : Subject where
  title := "5G security: interfaces with the outside, authorization of what is asked (33.501 12.4, 12.5, 15.4)"
  members := [⟨nefAuthorizesTheAf.watch⟩, ⟨capifChoosesTheMethod.watch⟩, ⟨producerAuthorizesTheConsumer.watch⟩]
  scenario := securityCourse 1 nefAuthorizesTheAf.respected ++
    securityCourse 2 capifChoosesTheMethod.respected ++
    securityCourse 3 producerAuthorizesTheConsumer.respected
  together := Or.inr (by decide +kernel)

def serviceSubject7 : Subject where
  title := "5G security: interfaces with the outside, an AF and the use of a slice (33.501 16.6)"
  members := [⟨insideAfMayGetTheSlice.watch⟩, ⟨outsideAfGetsNoSlice.watch⟩, ⟨quotaAfIsAuthenticated.watch⟩, ⟨quotaAfGetsItsToken.watch⟩, ⟨afSubscribesAtTheNef.watch⟩, ⟨outsideAfNamesItsService.watch⟩, ⟨nefAnswersTheAf.watch⟩, ⟨nefChecksTheAfToken.watch⟩, ⟨nefMayLookForTheNsacf.watch⟩, ⟨unauthorizedAfGetsNoQuery.watch⟩, ⟨nefForwardsToTheNsacf.watch⟩, ⟨nsacfConfirms.watch⟩, ⟨nsacfNotifiesTheNef.watch⟩, ⟨nefNotifiesTheAf.watch⟩]
  scenario := securityCourse 1 insideAfMayGetTheSlice.respected ++
    securityCourse 2 outsideAfGetsNoSlice.respected ++
    securityCourse 3 quotaAfIsAuthenticated.respected ++
    securityCourse 4 quotaAfGetsItsToken.respected ++
    securityCourse 5 afSubscribesAtTheNef.respected ++
    securityCourse 6 outsideAfNamesItsService.respected ++
    securityCourse 7 nefAnswersTheAf.respected ++
    securityCourse 8 nefChecksTheAfToken.respected ++
    securityCourse 9 nefMayLookForTheNsacf.respected ++
    securityCourse 10 unauthorizedAfGetsNoQuery.respected ++
    securityCourse 11 nefForwardsToTheNsacf.respected ++
    securityCourse 12 nsacfConfirms.respected ++
    securityCourse 13 nsacfNotifiesTheNef.respected ++
    securityCourse 14 nefNotifiesTheAf.respected
  together := Or.inr (by decide +kernel)

def serviceSubject8 : Subject where
  title := "5G security: interfaces with the outside, media related information: the tunnel (33.501 18.1, 18.2.1, 18.2.2, 18.3)"
  members := [⟨mriIsProtected.watch⟩, ⟨upfConnectsToTheProxy.watch⟩, ⟨quicFollowsTheTlsProfile.watch⟩, ⟨proxyAddressIsGiven.watch⟩, ⟨proxyCertificateIsMatched.watch⟩, ⟨proxyCertificateFollowsTheProfile.watch⟩, ⟨tunnelCarriesTheMri.watch⟩, ⟨upfTakesTheMriOut.watch⟩, ⟨optionCarriesTheMri.watch⟩]
  scenario := securityCourse 1 mriIsProtected.respected ++
    securityCourse 2 upfConnectsToTheProxy.respected ++
    securityCourse 3 quicFollowsTheTlsProfile.respected ++
    securityCourse 4 proxyAddressIsGiven.respected ++
    securityCourse 5 proxyCertificateIsMatched.respected ++
    securityCourse 6 proxyCertificateFollowsTheProfile.respected ++
    securityCourse 7 tunnelCarriesTheMri.respected ++
    securityCourse 8 upfTakesTheMriOut.respected ++
    securityCourse 9 optionCarriesTheMri.respected
  together := Or.inr (by decide +kernel)

def serviceSubject9 : Subject where
  title := "5G security: interfaces with the outside, media related information: Forwarded mode (33.501 18.2.3 to 18.2.7)"
  members := [⟨forwardedModeMayBeUsed.watch⟩, ⟨transformIsNegotiated.watch⟩, ⟨mriIsAppended.watch⟩, ⟨noMriHasLengthZero.watch⟩, ⟨noMriHasNoOtherField.watch⟩, ⟨connectionIdIsReplaced.watch⟩, ⟨upfDecryptsTheMri.watch⟩, ⟨forwardedModeHasItsOwnContext.watch⟩, ⟨mriKeyIsExported.watch⟩, ⟨mriKeyIsRenewed.watch⟩, ⟨mriNonceIsMade.watch⟩, ⟨mriCounterStartsAtZero.watch⟩, ⟨mriCounterGoesUp.watch⟩, ⟨wrappedCounterIsSent.watch⟩, ⟨mriCounterIsAcceptedOnce.watch⟩, ⟨reusedCounterIsNotForwarded.watch⟩, ⟨vcidIsNotReused.watch⟩]
  scenario := securityCourse 1 forwardedModeMayBeUsed.respected ++
    securityCourse 2 transformIsNegotiated.respected ++
    securityCourse 3 mriIsAppended.respected ++
    securityCourse 4 noMriHasLengthZero.respected ++
    securityCourse 5 noMriHasNoOtherField.respected ++
    securityCourse 6 connectionIdIsReplaced.respected ++
    securityCourse 7 upfDecryptsTheMri.respected ++
    securityCourse 8 forwardedModeHasItsOwnContext.respected ++
    securityCourse 9 mriKeyIsExported.respected ++
    securityCourse 10 mriKeyIsRenewed.respected ++
    securityCourse 11 mriNonceIsMade.respected ++
    securityCourse 12 mriCounterStartsAtZero.respected ++
    securityCourse 13 mriCounterGoesUp.respected ++
    securityCourse 14 wrappedCounterIsSent.respected ++
    securityCourse 15 mriCounterIsAcceptedOnce.respected ++
    securityCourse 16 reusedCounterIsNotForwarded.respected ++
    securityCourse 17 vcidIsNotReused.respected
  together := Or.inr (by decide +kernel)

def serviceSubject10 : Subject where
  title := "5G security: EAP-TLS and other EAP methods, every additional method (33.501 B.1, B.3)"
  members := [⟨privateNetworksUseNais.watch⟩, ⟨realmIsAlwaysThere.watch⟩, ⟨additionalMethodBindsTheNetwork.watch⟩, ⟨emskGivesKausf.watch⟩, ⟨seafNamesTheNetwork.watch⟩, ⟨ausfChecksTheNetwork.watch⟩, ⟨unentitledNetworkGetsNoKey.watch⟩]
  scenario := securityCourse 1 privateNetworksUseNais.respected ++
    securityCourse 2 realmIsAlwaysThere.respected ++
    securityCourse 3 additionalMethodBindsTheNetwork.respected ++
    securityCourse 4 emskGivesKausf.respected ++
    securityCourse 5 seafNamesTheNetwork.respected ++
    securityCourse 6 ausfChecksTheNetwork.respected ++
    securityCourse 7 unentitledNetworkGetsNoKey.respected
  together := Or.inr (by decide +kernel)

def serviceSubject11 : Subject where
  title := "5G security: EAP-TLS and other EAP methods, parameters of every request (33.501 B.2.1.1)"
  members := [⟨requestHasItsParameters.watch⟩, ⟨parametersStayTheSame.watch⟩]
  scenario := securityCourse 1 requestHasItsParameters.respected ++
    securityCourse 2 parametersStayTheSame.respected
  together := Or.inr (by decide +kernel)

def serviceSubject12 : Subject where
  title := "5G security: EAP-TLS and other EAP methods, EAP-TLS: start (33.501 B.2.1.1, steps 1 to 7)"
  members := [⟨ueRegistersForEapTls.watch⟩, ⟨onlyTheUsernameIsEncrypted.watch⟩, ⟨realmIsNotEncrypted.watch⟩, ⟨seafStartsEapTls.watch⟩, ⟨ausfAsksTheUdmForEapTls.watch⟩, ⟨udmSelectsAfterTheSupi.watch⟩, ⟨udmIndicatesEapTls.watch⟩, ⟨ausfStartsEapTls.watch⟩]
  scenario := securityCourse 1 ueRegistersForEapTls.respected ++
    securityCourse 2 onlyTheUsernameIsEncrypted.respected ++
    securityCourse 3 realmIsNotEncrypted.respected ++
    securityCourse 4 seafStartsEapTls.respected ++
    securityCourse 5 ausfAsksTheUdmForEapTls.respected ++
    securityCourse 6 udmSelectsAfterTheSupi.respected ++
    securityCourse 7 udmIndicatesEapTls.respected ++
    securityCourse 8 ausfStartsEapTls.respected
  together := Or.inr (by decide +kernel)

def serviceSubject13 : Subject where
  title := "5G security: EAP-TLS and other EAP methods, EAP-TLS: exchange (33.501 B.2.1.1, steps 7 to 19)"
  members := [⟨seafPassesEapTlsToTheUe.watch⟩, ⟨seafPassesEapTlsToTheAusf.watch⟩, ⟨ueAnswersTheTlsStart.watch⟩, ⟨ausfAnswersTheClientHello.watch⟩, ⟨ueAuthenticatesTheServer.watch⟩, ⟨ueSendsItsCertificate.watch⟩, ⟨falseServerGetsNoCertificate.watch⟩, ⟨ausfAuthenticatesTheClient.watch⟩, ⟨foreignCertificateIsNotAccepted.watch⟩, ⟨verifiedClientGoesOn.watch⟩, ⟨failedClientDoesNotGoOn.watch⟩, ⟨ueEndsWithAnEmptyMessage.watch⟩]
  scenario := securityCourse 1 seafPassesEapTlsToTheUe.respected ++
    securityCourse 2 seafPassesEapTlsToTheAusf.respected ++
    securityCourse 3 ueAnswersTheTlsStart.respected ++
    securityCourse 4 ausfAnswersTheClientHello.respected ++
    securityCourse 5 ueAuthenticatesTheServer.respected ++
    securityCourse 6 ueSendsItsCertificate.respected ++
    securityCourse 7 falseServerGetsNoCertificate.respected ++
    securityCourse 8 ausfAuthenticatesTheClient.respected ++
    securityCourse 9 foreignCertificateIsNotAccepted.respected ++
    securityCourse 10 verifiedClientGoesOn.respected ++
    securityCourse 11 failedClientDoesNotGoOn.respected ++
    securityCourse 12 ueEndsWithAnEmptyMessage.respected
  together := Or.inr (by decide +kernel)

def serviceSubject14 : Subject where
  title := "5G security: EAP-TLS and other EAP methods, EAP-TLS: end (33.501 B.2.1.1, steps 20 and 21)"
  members := [⟨ausfEndsEapTls.watch⟩, ⟨seafEndsEapTls.watch⟩, ⟨ueEndsEapTls.watch⟩]
  scenario := securityCourse 1 ausfEndsEapTls.respected ++
    securityCourse 2 seafEndsEapTls.respected ++
    securityCourse 3 ueEndsEapTls.respected
  together := Or.inr (by decide +kernel)

def serviceSubject15 : Subject where
  title := "5G security: EAP-TLS and other EAP methods, privacy and revocation (33.501 B.2.1.2.2, B.2.2)"
  members := [⟨tlsPrivacyIsSupported.watch⟩, ⟨nasDoesNotUndoTlsPrivacy.watch⟩, ⟨nullSchemeMayHaveAnEmptyName.watch⟩, ⟨certificateWaitsForTls.watch⟩, ⟨certificateIsNotInClear.watch⟩, ⟨staplingMayBeSupported.watch⟩, ⟨revokedListsMayBeSent.watch⟩, ⟨revokedListsMayBeStored.watch⟩, ⟨statusMayBeAskedOnline.watch⟩]
  scenario := securityCourse 1 tlsPrivacyIsSupported.respected ++
    securityCourse 2 nasDoesNotUndoTlsPrivacy.respected ++
    securityCourse 3 nullSchemeMayHaveAnEmptyName.respected ++
    securityCourse 4 certificateWaitsForTls.respected ++
    securityCourse 5 certificateIsNotInClear.respected ++
    securityCourse 6 staplingMayBeSupported.respected ++
    securityCourse 7 revokedListsMayBeSent.respected ++
    securityCourse 8 revokedListsMayBeStored.respected ++
    securityCourse 9 statusMayBeAskedOnline.respected
  together := Or.inr (by decide +kernel)

def serviceSubject16 : Subject where
  title := "5G security: services of security seen from inside, the services that are offered (33.501 14.1 to 14.4)"
  members := [⟨securityServicesAreOffered.watch⟩, ⟨akaServicesResynchronize.watch⟩, ⟨staleParametersAreDeleted.watch⟩, ⟨udmAsksForTheDeletion.watch⟩, ⟨wrappedCounterIsAnError.watch⟩, ⟨akmaDataMayBeGiven.watch⟩, ⟨akmaDataNeedTheSubscription.watch⟩]
  scenario := securityCourse 1 securityServicesAreOffered.respected ++
    securityCourse 2 akaServicesResynchronize.respected ++
    securityCourse 3 staleParametersAreDeleted.respected ++
    securityCourse 4 udmAsksForTheDeletion.respected ++
    securityCourse 5 wrappedCounterIsAnError.respected ++
    securityCourse 6 akmaDataMayBeGiven.respected ++
    securityCourse 7 akmaDataNeedTheSubscription.respected
  together := Or.inr (by decide +kernel)

def serviceSubject17 : Subject where
  title := "5G security: services of security seen from inside, a new authentication asked through the UDM (33.501 14.2.6, 14.2.7)"
  members := [⟨nfNamesTheUeToTheUdm.watch⟩, ⟨udmNamesTheUeToTheAmf.watch⟩, ⟨amfTellsTheOutcome.watch⟩]
  scenario := securityCourse 1 nfNamesTheUeToTheUdm.respected ++
    securityCourse 2 udmNamesTheUeToTheAmf.respected ++
    securityCourse 3 amfTellsTheOutcome.respected
  together := Or.inr (by decide +kernel)

def serviceSubject18 : Subject where
  title := "5G security: services of security seen from inside, the operations of the NSSAAF (33.501 14.4)"
  members := [⟨nssaafRequestHasItsInputs.watch⟩, ⟨nssaafRelaysToTheServer.watch⟩, ⟨nssaafAnswerHasItsOutputs.watch⟩, ⟨nssaafNotificationHasItsInputs.watch⟩, ⟨aiwRequestHasItsInputs.watch⟩, ⟨nssaafRelaysForTheHolder.watch⟩, ⟨aiwAnswerHasItsOutputs.watch⟩]
  scenario := securityCourse 1 nssaafRequestHasItsInputs.respected ++
    securityCourse 2 nssaafRelaysToTheServer.respected ++
    securityCourse 3 nssaafAnswerHasItsOutputs.respected ++
    securityCourse 4 nssaafNotificationHasItsInputs.respected ++
    securityCourse 5 aiwRequestHasItsInputs.respected ++
    securityCourse 6 nssaafRelaysForTheHolder.respected ++
    securityCourse 7 aiwAnswerHasItsOutputs.respected
  together := Or.inr (by decide +kernel)

def serviceSubject19 : Subject where
  title := "5G security: schemes for the SUCI and NULL algorithms, schemes (33.501 C)"
  members := [⟨oversizedSuciIsNotSent.watch⟩, ⟨oversizedSuciMayBeRejected.watch⟩, ⟨nullSuciNeedNotBeFresh.watch⟩, ⟨profilesAreImplemented.watch⟩, ⟨eciesFollowsItsStandards.watch⟩, ⟨oldEciesIsNotUsed.watch⟩, ⟨usernameIsInUtf8.watch⟩, ⟨freshSuciHasItsKeys.watch⟩, ⟨ephemeralPairIsNotUsedTwice.watch⟩, ⟨suciIsOpenedWithItsKeys.watch⟩]
  scenario := securityCourse 1 oversizedSuciIsNotSent.respected ++
    securityCourse 2 oversizedSuciMayBeRejected.respected ++
    securityCourse 3 nullSuciNeedNotBeFresh.respected ++
    securityCourse 4 profilesAreImplemented.respected ++
    securityCourse 5 eciesFollowsItsStandards.respected ++
    securityCourse 6 oldEciesIsNotUsed.respected ++
    securityCourse 7 usernameIsInUtf8.respected ++
    securityCourse 8 freshSuciHasItsKeys.respected ++
    securityCourse 9 ephemeralPairIsNotUsedTwice.respected ++
    securityCourse 10 suciIsOpenedWithItsKeys.respected
  together := Or.inr (by decide +kernel)

def serviceSubject20 : Subject where
  title := "5G security: schemes for the SUCI and NULL algorithms, algorithms (33.501 D)"
  members := [⟨nullCipheringIsProcessedAlike.watch⟩, ⟨nullKeystreamNeedsTheLengthOnly.watch⟩, ⟨nullIntegrityIsProcessedAlike.watch⟩, ⟨nullIntegrityHasNoReplayProtection.watch⟩, ⟨nullMacIsNotChecked.watch⟩, ⟨signallingHasNoNullIntegrity.watch⟩, ⟨dataHaveNoNullIntegrity.watch⟩, ⟨plaintextIsRecovered.watch⟩, ⟨macIsAppended.watch⟩, ⟨macIsCompared.watch⟩, ⟨algorithmsAreThoseOfEps.watch⟩]
  scenario := securityCourse 1 nullCipheringIsProcessedAlike.respected ++
    securityCourse 2 nullKeystreamNeedsTheLengthOnly.respected ++
    securityCourse 3 nullIntegrityIsProcessedAlike.respected ++
    securityCourse 4 nullIntegrityHasNoReplayProtection.respected ++
    securityCourse 5 nullMacIsNotChecked.respected ++
    securityCourse 6 signallingHasNoNullIntegrity.respected ++
    securityCourse 7 dataHaveNoNullIntegrity.respected ++
    securityCourse 8 plaintextIsRecovered.respected ++
    securityCourse 9 macIsAppended.respected ++
    securityCourse 10 macIsCompared.respected ++
    securityCourse 11 algorithmsAreThoseOfEps.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
