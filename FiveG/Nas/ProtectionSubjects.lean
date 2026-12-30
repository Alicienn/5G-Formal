import FiveG.Nas.Story
import FiveG.Nas.SecurityContexts
import FiveG.Nas.ContextTransfer
import FiveG.Nas.SecureExchange
import FiveG.Nas.NasCount
import FiveG.Nas.IntegrityChecking
import FiveG.Nas.Ciphering

/-! The subjects of NAS security (24.501 4.4): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas

/-- UEs and AMFs that create, keep, delete and store 5G NAS security contexts. -/
def securityContextsScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ on ksiToDelete [setsNoKey] ++ ends)
  ++ story 2000 "UE2" (know [isUe, kausfInvalid]
    ++ on startsInitialRegistration [deletes ngKsi] ++ ends)
  ++ story 3000 "UE3" (know [isUe, dualRegistration]
    ++ on performsEpsAttach [takesIntoUse epsContext] ++ ends)
  ++ story 4000 "UE4" (know [isUe, dualRegistration]
    ++ on startsInitialRegistration [takesIntoUse fiveGContext] ++ ends)
  ++ story 5000 "UE5" (know [isUe, holdsNonCurrent]
    ++ on partialCreated [deletes nonCurrentContext] ++ ends)
  ++ story 6000 "UE6" (know [isUe, newIsPartial] ++ lack [multipleRecords]
    ++ on takenIntoUseBySmc [deletes previousCurrent] ++ ends)
  ++ story 7000 "AMF7" (know [isNetwork, newIsPartial]
    ++ on takenIntoUseBySmc [deletes previousCurrent] ++ ends)
  ++ story 8000 "UE8" (know [isUe, newIsPartial, multipleRecords, samePlmnAndAccess]
    ++ on takenIntoUseBySmc [replacesFirstRecord] ++ ends)
  ++ story 9000 "UE9" (know [isUe, inEmergencyRegistration]
    ++ on nullContextCreated [deletes previousCurrent] ++ ends)
  ++ story 10000 "UE10" (know [isUe, currentIsNullEmergency]
    ++ on entersDeregistered [] [updatesUsim] ++ ends)
  ++ story 11000 "UE11" (know [isUe, currentIsNullEmergency]
    ++ on leavesEmergencyServices [deletes currentContext] ++ ends)
  ++ story 12000 "UE12" (know [isUe, hadCurrentNative]
    ++ on takenIntoUseFromS1 [makesNonCurrent previousNative] ++ ends)
  ++ story 13000 "UE13" (know [isUe, hadCurrentNative]
    ++ on takenIntoUseFromS1 [] [deletes previousNative] ++ ends)
  ++ story 14000 "UE14" (know [isUe, holdsCurrentMapped]
    ++ on derivesMapped [deletes currentMapped] ++ ends)
  ++ story 15000 "UE15" (know [isUe, newIsFullNonCurrent, holdsCurrentMapped]
    ++ on takenIntoUseBySmc [deletes currentMapped] ++ ends)
  ++ story 16000 "UE16" (know [isUe, holdsCurrentMapped, holdsFullNonCurrent]
    ++ on registeredToDeregistered [makesCurrent fullNonCurrent] ++ ends)
  ++ story 17000 "UE17" (know [isUe, singleRegistration, networkSupportsN26, holdsMapped]
    ++ on idleChangeToS1Done [deletes mappedContext] ++ ends)
  ++ story 18000 "UE18" (know [isUe, singleRegistration, networkSupportsN26, holdsMapped]
    ++ on connectedChangeToS1Done [deletes mappedContext] ++ ends)
  ++ story 19000 "UE19" (know [isUe, singleRegistration, networkSupportsN26, holdsFullNonCurrent]
    ++ on idleChangeFromS1 [makesCurrent fullNonCurrent] ++ ends)
  ++ story 20000 "UE20" (know [isUe, singleAccessOnly]
    ++ on leavesDeregistered [invalidates storedContext] ++ ends)
  ++ story 21000 "UE21" (know [isUe, singleAccessOnly] ++ lack [currentIsNullEmergency]
    ++ on entersDeregistered [storesValid] ++ ends)
  ++ story 22000 "UE22" (know [isUe, singleAccessOnly]
    ++ on leavesDeregistered [] [storesValid] ++ ends)
  ++ story 23000 "UE23" (know [isUe, bothAccessCapable, samePlmnOverBoth] ++ lack [changeOverBoth]
    ++ on entersDeregistered [] [storesBothValid] ++ ends)

def securityContextsSubject : Subject where
  title := "NAS: 5G NAS security contexts"
  members := [⟨deletesKsiFully.watch⟩, ⟨deletesKsiForInvalidKausf.watch⟩, ⟨attachUsesEpsContext.watch⟩, ⟨registrationUses5gContext.watch⟩, ⟨authenticationDropsNonCurrent.watch⟩, ⟨partialReplacesCurrent.watch⟩, ⟨amfDropsPreviousCurrent.watch⟩, ⟨recordsTakeNewContext.watch⟩, ⟨nullContextReplacesCurrent.watch⟩, ⟨nullContextNotStored.watch⟩, ⟨nullContextEndsWithEmergency.watch⟩, ⟨mappedKeepsNative.watch⟩, ⟨mappedSparesNative.watch⟩, ⟨newMappedReplacesMapped.watch⟩, ⟨nativeReplacesMapped.watch⟩, ⟨deregistrationRestoresNative.watch⟩, ⟨idleS1DropsMapped.watch⟩, ⟨connectedS1DropsMapped.watch⟩, ⟨idleN1RestoresNative.watch⟩, ⟨marksStoredInvalid.watch⟩, ⟨storesWhenDeregistered.watch⟩, ⟨storesOnlyWhenDeregistered.watch⟩, ⟨storesBothOnlyTogether.watch⟩]
  scenario := securityContextsScenario
  together := Or.inr (by decide +kernel)

/-- AMFs and UEs at inter-system changes and handovers in 5GMM-CONNECTED mode. -/
def contextTransferScenario : List Event :=
  story 1000 "AMF1" (know [isNetwork, singleRegistration, networkSupportsN26] ++ lack [emergencyPdn]
    ++ on preparesFromS1 [performs mappedConstruction] ++ ends)
  ++ story 2000 "AMF2" (know [isNetwork, singleRegistration, networkSupportsN26, emergencyPdn, noEpsContext]
    ++ on preparesFromS1 [containerHas nullAlgorithms] ++ ends)
  ++ story 3000 "UE3" (know [isUe, singleRegistration, networkSupportsN26] ++ lack [emergencyPdn]
    ++ on toldToLeaveS1 [performs mappedGeneration] ++ ends)
  ++ story 4000 "UE4" (know [isUe, singleRegistration, networkSupportsN26, macNotVerified]
    ++ on toldToLeaveS1 [discardsContainer] ++ ends)
  ++ story 5000 "UE5" (know [isUe, singleRegistration, networkSupportsN26, emergencyPdn, nullInContainer]
    ++ on toldToLeaveS1 [performs localMappedKey] ++ ends)
  ++ story 6000 "UE6" (know [isUe, singleRegistration, networkSupportsN26]
    ++ on changeFromS1Failed [deletes newMapped] ++ ends)
  ++ story 7000 "AMF7" (know [isNetwork]
    ++ on handoverAtTarget [performs newContextDerivation] ++ ends)
  ++ story 8000 "AMF8" (know [isNetwork, derivesNewContext, fromNewKamf]
    ++ on handoverAtTarget [containerHas lowCountBits] ++ ends)
  ++ story 9000 "AMF9" (know [isNetwork, derivesNewContext, fromNewKamf]
    ++ on handoverAtTarget [zeroesBothCounts] ++ ends)
  ++ story 10000 "UE10" (know [isUe] ++ lack [countNotValid, macNotVerified]
    ++ on toldToHandOver [performs newContextDerivation] ++ ends)
  ++ story 11000 "UE11" (know [isUe, countNotValid]
    ++ on toldToHandOver [discardsContainer] ++ ends)
  ++ story 12000 "UE12" (know [isUe, samePlmnOnBoth, byS1Change] ++ lack [connected .non]
    ++ on acceptAfterNewContext [activatesElsewhere] ++ ends)
  ++ story 13000 "AMF13" (know [isNetwork, samePlmnOnBoth, byS1Change, nativeOnNon3gpp] ++ lack [connected .non]
    ++ on acceptAfterNewContext [performs reactivationBySmc] ++ ends)
  ++ story 14000 "UE14" (know [isUe, samePlmnOnBoth, byHandover, newKamfIndicated] ++ lack [connected .non]
    ++ on acceptAfterNewContext [zeroesElsewhere] ++ ends)
  ++ story 15000 "UE15" (know [isUe, samePlmnOnBoth, byHandover] ++ lack [connected .non, newKamfIndicated]
    ++ on acceptAfterNewContext [] [zeroesElsewhere] ++ ends)
  ++ story 16000 "AMF16" (know [isNetwork, samePlmnOnBoth, byS1Change, nativeOnNon3gpp, connected .non]
    ++ on newContextFor3gpp [sendsSmcOver .gpp] ++ ends)
  ++ story 17000 "AMF17" (know [isNetwork, samePlmnOnBoth, byHandover, connected .non, newKamfIndicated]
    ++ on newContextFor3gpp [zeroesElsewhere] ++ ends)
  ++ story 18000 "AMF18" (know [isNetwork, samePlmnOnBoth, byHandover, connected .non] ++ lack [newKamfIndicated]
    ++ on newContextFor3gpp [] [zeroesElsewhere] ++ ends)
  ++ story 19000 "AMF19" (know [isNetwork, singleRegistration, networkSupportsN26]
    ++ on preparesToS1 [performs mappedEpsPreparation] ++ ends)
  ++ story 20000 "UE20" (know [isUe, singleRegistration, networkSupportsN26] ++ lack [countNotValid]
    ++ on toldToGoToS1 [performs kasmeFromSequence] ++ ends)
  ++ story 21000 "UE21" (know [isUe, singleRegistration, networkSupportsN26, countNotValid]
    ++ on toldToGoToS1 [discardsContainer] ++ ends)
  ++ story 22000 "UE22" (know [isUe]
    ++ on changeToS1Failed [deletes newMappedEps] ++ ends)

def contextTransferSubject : Subject where
  title := "NAS: security contexts at changes in 5GMM-CONNECTED mode"
  members := [⟨amfMapsFromEps.watch⟩, ⟨amfNullForEmergency.watch⟩, ⟨ueMapsFromEps.watch⟩, ⟨ueRejectsBadMapping.watch⟩, ⟨ueNullForEmergency.watch⟩, ⟨failedChangeDropsMapped.watch⟩, ⟨targetMayDerive.watch⟩, ⟨targetFillsContainer.watch⟩, ⟨newKamfZeroesCounts.watch⟩, ⟨ueDerivesAtHandover.watch⟩, ⟨ueRejectsBadHandover.watch⟩, ⟨activatesForNon3gpp.watch⟩, ⟨mayReactivateNative.watch⟩, ⟨zeroesNon3gppCounts.watch⟩, ⟨keepsNon3gppCounts.watch⟩, ⟨commandsOtherAccess.watch⟩, ⟨zeroesConnectedNon3gpp.watch⟩, ⟨keepsConnectedNon3gppCounts.watch⟩, ⟨amfMapsToEps.watch⟩, ⟨ueMapsToEps.watch⟩, ⟨ueRejectsBadEpsCount.watch⟩, ⟨failedChangeDropsEps.watch⟩]
  scenario := contextTransferScenario
  together := Or.inr (by decide +kernel)

/-- UEs and AMFs that set up and use the secure exchange of NAS messages. -/
def secureExchangeScenario : List Event :=
  story 1000 "UE1" (know [isUe, contextInUse] ++ lack [messageIs securityCompleteName]
    ++ on sendsNasMessage [protects withCurrentContext] ++ ends)
  ++ story 2000 "AMF2" (know [isNetwork, secureExchange] ++ lack [messageIs securityCommandName]
    ++ on sendsNasMessage [protects withCurrentContext] ++ ends)
  ++ story 3000 "UE3" (know [isUe, secureExchange] ++ lack [allowedUnciphered, messageIs securityCompleteName]
    ++ on sendsNasMessage [protects cipheringCurrent] ++ ends)
  ++ story 4000 "AMF4" (know [isNetwork, secureExchange] ++ lack [messageIs securityCommandName]
    ++ on sendsNasMessage [protects cipheringCurrent] ++ ends)
  ++ story 5000 "UE5" (know [isUe, inReauthentication, holdsCurrent]
    ++ on sendsNasMessage [protects withCurrentContext] ++ ends)
  ++ story 6000 "UE6" (know [isUe, newContextWaiting, holdsCurrent] ++ lack [messageIs securityCommandName, messageIs securityCompleteName]
    ++ on sendsNasMessage [protects withCurrentContext] ++ ends)
  ++ story 7000 "UE7" (know [isUe]
    ++ on sendsRequestAfterS1 [protects withMappedContext] ++ ends)
  ++ story 8000 "AMF8" (know [isNetwork, choosesNative]
    ++ on getsRequestAfterS1 [runsSmc] ++ ends)
  ++ story 9000 "UE9" (know [isUe, fromS1Idle, singleRegistration, hasValidNative]
    ++ on sendsInitialMessage [protects withNativeContext] ++ ends)
  ++ story 10000 "AMF10" (know [isNetwork, fromS1Idle, nativeKsiGiven]
    ++ on getsInitialMessage [performs ksiAvailability] ++ ends)
  ++ story 11000 "AMF11" (know [isNetwork, fromS1Idle, nativeKsiGiven, verifiedAtAmf]
    ++ on getsInitialMessage [deletes epsOfMme] ++ ends)
  ++ story 12000 "AMF12" (know [isNetwork, verifiedAtAmf] ++ lack [fromS1Idle]
    ++ on getsInitialMessage [repliesSecurelyOrSecures] ++ ends)
  ++ story 13000 "AMF13" (know [isNetwork, fromS1Idle, cameUnprotected, supportsN26] ++ lack [epsNullAlgorithms]
    ++ on getsInitialMessage [mapsOrAuthenticates] ++ ends)
  ++ story 14000 "AMF14" (know [isNetwork]
    ++ on freshContextReady [runsSmc] ++ ends)
  ++ story 15000 "UE15" (know [isUe]
    ++ on handoverDone [keepsSecureExchange] ++ ends)
  ++ story 16000 "UE16" (know [isUe]
    ++ on exchangeCut [endsSecureExchange] ++ ends)
  ++ story 17000 "UE17" (know [isUe, hasValidContext] ++ lack [fromS1Idle]
    ++ on sendsInitialMessage [protects withCurrentContext] ++ ends)
  ++ story 18000 "UE18" (know [isUe]
    ++ on registersAgain [followsMultipleRegistration] ++ ends)

def secureExchangeSubject : Subject where
  title := "NAS: secure exchange of NAS messages"
  members := [⟨ueProtectsAll.watch⟩, ⟨amfProtectsAll.watch⟩, ⟨ueCiphersAll.watch⟩, ⟨amfCiphersAll.watch⟩, ⟨reauthenticationProtected.watch⟩, ⟨currentUntilCommand.watch⟩, ⟨requestWithMapped.watch⟩, ⟨nativeMeansCommand.watch⟩, ⟨idleRequestWithNative.watch⟩, ⟨amfChecksInitial.watch⟩, ⟨amfResecuresFromS1.watch⟩, ⟨amfMayResecure.watch⟩, ⟨amfAnswersUnprotected.watch⟩, ⟨freshContextByCommand.watch⟩, ⟨exchangeOutlivesHandover.watch⟩, ⟨exchangeEnds.watch⟩, ⟨initialWithCurrent.watch⟩, ⟨multipleRegistrations.watch⟩]
  scenario := secureExchangeScenario
  together := Or.inr (by decide +kernel)

/-- UEs and AMFs that keep, send, estimate and wrap their NAS COUNTs. -/
def nasCountScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ on createsContext [keepsCountPairs] ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ on feedsCount [padsCount] ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ on storesCounts [keepsCountAs uplinkCount nextToUse] ++ ends)
  ++ story 4000 "AMF4" (know [isNetwork]
    ++ on storesCounts [keepsCountAs uplinkCount largestChecked] ++ ends)
  ++ story 5000 "UE5" (know [isUe, protectedMessage]
    ++ on sendsNasMessage [givesSequenceNumber] ++ ends)
  ++ story 6000 "UE6" (know [isUe] ++ lack [initialMessage]
    ++ on sentProtected [increments sequencePart] ++ ends)
  ++ story 7000 "UE7" (know [isUe, initialMessage, rrcFailed]
    ++ on sentProtected [] [increments sequencePart] ++ ends)
  ++ story 8000 "UE8" (know [isUe, protectedMessage]
    ++ on sendsNasMessage [macCovers sequenceAndMessage] ++ ends)
  ++ story 9000 "AMF9" (know [isNetwork]
    ++ on preparesFromS1 [macCovers containerFromOctet7] ++ ends)
  ++ story 10000 "AMF10" (know [isNetwork, derivesNewContext]
    ++ on handoverAtTarget [macCovers containerFromOctet7] ++ ends)
  ++ story 11000 "UE11" (know [isUe, withContainer]
    ++ on sendsInitialMessage [keyStreamFor containerValue] ++ ends)
  ++ story 12000 "UE12" (know [isUe, toBeCiphered] ++ lack [initialMessage]
    ++ on sendsNasMessage [keyStreamFor fromOctet8] ++ ends)
  ++ story 13000 "UE13" (know [isUe, seenAsReplay]
    ++ on getsNasMessage [handlesAsIn "4.4.3.2"] ++ ends)
  ++ story 14000 "UE14" (know [isUe] ++ lack [seenAsReplay]
    ++ on getsNasMessage [takesReceivedSequence] ++ ends)
  ++ story 15000 "UE15" (know [isUe, surelyNew] ++ lack [seenAsReplay]
    ++ on getsNasMessage [estimatesLower] ++ ends)
  ++ story 16000 "UE16" (know [isUe] ++ lack [surelyNew, seenAsReplay]
    ++ on getsNasMessage [estimatesHigher] ++ ends)
  ++ story 17000 "UE17" (know [isUe, countAccepted] ++ lack [usesNullIntegrity]
    ++ on getsNasMessage [] [acceptsCount] ++ ends)
  ++ story 18000 "UE18" (know [isUe, integrityProtected] ++ lack [usesNullIntegrity, failsIntegrity]
    ++ on getsNasMessage [storesEstimate] ++ ends)
  ++ story 19000 "UE19" (know [isUe, changeInConnected]
    ++ on derivesMapped [zeroesBothCounts] ++ ends)
  ++ story 20000 "AMF20" (know [isNetwork]
    ++ on preparesFromS1 [increments downlinkCount] ++ ends)
  ++ story 21000 "AMF21" (know [isNetwork] ++ lack [lowCountNative]
    ++ on countNearWrap [triggersAuthentication] ++ ends)
  ++ story 22000 "AMF22" (know [isNetwork, lowCountNative]
    ++ on countNearWrap [activatesLowOrAuthenticates] ++ ends)
  ++ story 23000 "UE23" (know [isUe] ++ lack [usesNullIntegrity]
    ++ on countWrapped [releasesSignalling] ++ ends)
  ++ story 24000 "UE24" (know [isUe] ++ lack [usesNullIntegrity]
    ++ on countWrapped [] [sendsPending] ++ ends)
  ++ story 25000 "UE25" (know [isUe] ++ lack [usesNullIntegrity]
    ++ on countWrapped [deletes ngKsi] ++ ends)
  ++ story 26000 "UE26" (know [isUe, usesNullIntegrity]
    ++ on countWrapped [allowsWrap] ++ ends)
  ++ story 27000 "AMF27" (know [isNetwork, usesNullIntegrity]
    ++ on countWrapped [] [triggersAuthentication] ++ ends)
  ++ story 28000 "UE28" (know [isUe, usesNullIntegrity]
    ++ on countWrapped [] [releasesConnectionLocally] ++ ends)

def nasCountSubject : Subject where
  title := "NAS: NAS COUNT and NAS sequence number"
  members := [⟨twoCountsPerAccess.watch⟩, ⟨countOf32Bits.watch⟩, ⟨ueStoredCounts.watch⟩, ⟨amfStoredCounts.watch⟩, ⟨sendsSequenceNumber.watch⟩, ⟨countsEachSent.watch⟩, ⟨noCountAfterRrcFailure.watch⟩, ⟨integrityCoversMessage.watch⟩, ⟨integrityCoversContainerFromS1.watch⟩, ⟨integrityCoversContainerAtHandover.watch⟩, ⟨keyStreamOfInitial.watch⟩, ⟨keyStreamOfOthers.watch⟩, ⟨replayAsIn.watch⟩, ⟨estimatesFromSequence.watch⟩, ⟨mayEstimateLower.watch⟩, ⟨estimatesHigherOtherwise.watch⟩, ⟨acceptsCountOnce.watch⟩, ⟨updatesAfterCheck.watch⟩, ⟨mappedCountsZero.watch⟩, ⟨countsAfterS1Container.watch⟩, ⟨authenticatesNearWrap.watch⟩, ⟨activatesOrAuthenticatesNearWrap.watch⟩, ⟨releasesAtWrap.watch⟩, ⟨doesNotSendAtWrap.watch⟩, ⟨deletesKsiAtWrap.watch⟩, ⟨wrapsWithNullIntegrity.watch⟩, ⟨amfCalmWithNullIntegrity.watch⟩, ⟨ueCalmWithNullIntegrity.watch⟩]
  scenario := nasCountScenario
  together := Or.inr (by decide +kernel)

/-- UEs and AMFs that protect, check, process and discard NAS messages. -/
def integrityCheckingScenario : List Event :=
  story 1000 "AMF1" (know [isNetwork] ++ lack [unauthenticatedEmergency, actsForFnRg, actsForN5gc, actsForAun3]
    ++ on choosesAlgorithms [] [selectsNullIntegrity] ++ ends)
  ++ story 2000 "UE2" (know [isUe, usesNullIntegrity, protectedMessage] ++ lack [toBeCiphered, messageIs securityCommandName, messageIs securityCompleteName]
    ++ on sendsNasMessage [setsHeader protectedHeader] ++ ends)
  ++ story 3000 "UE3" (know [isUe, usesNullIntegrity, headerSaysProtected]
    ++ on getsNasMessage [regardsAs protectedHeader] ++ ends)
  ++ story 4000 "UE4" (know [isUe, protectedMessage, toBeCiphered]
    ++ on sendsNasMessage [computesMac overCiphered] ++ ends)
  ++ story 5000 "UE5" (know [isUe, carries5gsm]
    ++ on sendsNasMessage [] [protects5gsmAlone] ++ ends)
  ++ story 6000 "UE6" (know [isUe] ++ lack [secureExchange, messageIs identityForSuci, messageIs authenticationRequestName, messageIs authenticationResultName, messageIs authenticationRejectName, messageIs rejectWithOtherCause, messageIs acceptNotSwitchOff, messageIs serviceRejectOtherCause]
    ++ on getsNasMessage [] [processesMessage] ++ ends)
  ++ story 7000 "AMF7" (know [isNetwork] ++ lack [secureExchange, messageIs registrationRequestName, messageIs identityResponseForSuci, messageIs authenticationResponseName, messageIs authenticationFailureName, messageIs securityRejectName, messageIs deregistrationRequestKind, messageIs deregistrationAcceptKind]
    ++ on getsNasMessage [] [processesMessage] ++ ends)
  ++ story 8000 "AMF8" (know [isNetwork, holdsCurrent, messageIs registrationRequestName] ++ lack [secureExchange]
    ++ on getsNasMessage [processesMessage] ++ ends)
  ++ story 9000 "UE9" (know [isUe, secureExchange] ++ lack [integrityProtected]
    ++ on getsNasMessage [] [processesMessage] ++ ends)
  ++ story 10000 "UE10" (know [isUe, secureExchange, failsIntegrity] ++ lack [messageIs securityCommandName]
    ++ on getsNasMessage [discardsMessage] ++ ends)
  ++ story 11000 "UE11" (know [isUe, failsIntegrity, messageIs securityCommandName]
    ++ on getsNasMessage [handlesAsIn "5.4.2.5"] ++ ends)
  ++ story 12000 "AMF12" (know [isNetwork, messageIs initialRegistrationKind, failsIntegrity] ++ lack [forEmergencyServices]
    ++ on getsNasMessage [authenticatesFirst] ++ ends)
  ++ story 13000 "AMF13" (know [isNetwork, messageIs initialRegistrationKind, failsIntegrity, forEmergencyServices]
    ++ on getsNasMessage [handlesAsIn "5.5.1.2.3"] ++ ends)
  ++ story 14000 "AMF14" (know [isNetwork, messageIs updatingKind, failsIntegrity, epsContainerVerified]
    ++ on getsNasMessage [mapsAndSecures] ++ ends)
  ++ story 15000 "AMF15" (know [isNetwork, messageIs updatingKind, failsIntegrity, onlyNonEmergency] ++ lack [epsContainerVerified]
    ++ on getsNasMessage [triggersAuthentication] ++ ends)
  ++ story 16000 "AMF16" (know [isNetwork, messageIs updatingKind, failsIntegrity] ++ lack [withEmergencySession]
    ++ on getsNasMessage [runsSmc] ++ ends)
  ++ story 17000 "AMF17" (know [isNetwork, afterInitialCheck]
    ++ on authenticationFailsAfterCheck [keeps fiveGmmContext] ++ ends)
  ++ story 18000 "AMF18" (know [isNetwork, messageIs deregistrationRequestKind, failsIntegrity, canAuthenticate] ++ lack [forSwitchOff]
    ++ on getsNasMessage [authenticatesFirst] ++ ends)
  ++ story 19000 "AMF19" (know [isNetwork, messageIs deregistrationRequestKind, failsIntegrity, forSwitchOff]
    ++ on getsNasMessage [ignores theMessage] ++ ends)
  ++ story 20000 "AMF20" (know [isNetwork, messageIs serviceRequestName, failsIntegrity, onlyNonEmergency]
    ++ on getsNasMessage [rejectsWithNine] ++ ends)
  ++ story 21000 "AMF21" (know [isNetwork, messageIs serviceRequestName, failsIntegrity, withEmergencySession]
    ++ on getsNasMessage [skipsToSmc] ++ ends)
  ++ story 22000 "AMF22" (know [isNetwork]
    ++ on serviceDoneAfterCheck [releasesNonEmergency] ++ ends)
  ++ story 23000 "AMF23" (know [isNetwork]
    ++ on serviceDoneAfterCheck [] [releasesEmergencySession] ++ ends)

def integrityCheckingSubject : Subject where
  title := "NAS: integrity protection and checking"
  members := [⟨nullIntegrityOnlyFor.watch⟩, ⟨headerWhateverAlgorithm.watch⟩, ⟨nullCountsAsProtection.watch⟩, ⟨ciphersBeforeMac.watch⟩, ⟨noProtectionOf5gsmAlone.watch⟩, ⟨ueWaitsForSecurity.watch⟩, ⟨amfWaitsForSecurity.watch⟩, ⟨amfProcessesDespiteMac.watch⟩, ⟨onlyCheckedOnceSecure.watch⟩, ⟨discardsFailedOnceSecure.watch⟩, ⟨failedCommandAsIn.watch⟩, ⟨authenticatesFailedRegistration.watch⟩, ⟨emergencyRegistrationAsIn.watch⟩, ⟨mayMapFailedUpdate.watch⟩, ⟨authenticatesFailedUpdate.watch⟩, ⟨securesFailedUpdate.watch⟩, ⟨keepsContextsAfterFailedAuthentication.watch⟩, ⟨shouldAuthenticateDeregistration.watch⟩, ⟨mayIgnoreDeregistration.watch⟩, ⟨rejectsFailedService.watch⟩, ⟨maySkipAuthenticationForEmergency.watch⟩, ⟨keepsOnlyEmergencySession.watch⟩, ⟨spareEmergencySession.watch⟩]
  scenario := integrityCheckingScenario
  together := Or.inr (by decide +kernel)

/-- UEs and AMFs that cipher, protect initial NAS messages and NAS IEs. -/
def cipheringScenario : List Event :=
  story 1000 "AMF1" (know [isNetwork, noCipheringConfigured]
    ++ on choosesAlgorithms [indicatesNullCiphering] ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ on sendsInitialMessage [handlesAsIn "4.4.6"] ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ on secureExchangeStarts [startsCiphering] ++ ends)
  ++ story 4000 "UE4" (know [isUe, toBeCiphered] ++ lack [initialMessage]
    ++ on sendsNasMessage [ciphersFromOctet8] ++ ends)
  ++ story 5000 "UE5" (know [isUe, cipheringStarted, unduly]
    ++ on getsNasMessage [discardsMessage] ++ ends)
  ++ story 6000 "UE6" (know [isUe, messageIs registrationRequestName] ++ lack [hasValidContext]
    ++ on sendsInitialMessage [sendsOnlyCleartext] ++ ends)
  ++ story 7000 "UE7" (know [isUe, hasValidContext, needsNonCleartext, messageIs registrationRequestName]
    ++ on sendsInitialMessage [containsWhole] ++ ends)
  ++ story 8000 "UE8" (know [isUe, hasValidContext, messageIs registrationRequestName] ++ lack [needsNonCleartext]
    ++ on sendsInitialMessage [omitsContainer] ++ ends)
  ++ story 9000 "UE9" (know [isUe, withContainer]
    ++ on sendsInitialMessage [setsHeader protectedHeader] ++ ends)
  ++ story 10000 "AMF10" (know [isNetwork, withContainer] ++ lack [cameUnprotected]
    ++ on getsInitialMessage [deciphersValueOf messageContainer] ++ ends)
  ++ story 11000 "UE11" (know [isUe, usesNullCiphering] ++ lack [keptOverOther]
    ++ on selectsOtherPlmn [deletes fiveGContext] ++ ends)
  ++ story 12000 "AMF12" (know [isNetwork, sorContainerIe]
    ++ on networkGivesContainer [protectedByHome] ++ ends)
  ++ story 13000 "UE13" (know [isUe, sorContainerIe]
    ++ on ueGivesContainer [generatesUeMac] ++ ends)

def cipheringSubject : Subject where
  title := "NAS: ciphering and initial NAS messages"
  members := [⟨nullCipheringWhenOff.watch⟩, ⟨initialAsIn446.watch⟩, ⟨startsCipheringWithExchange.watch⟩, ⟨ciphersPlainPart.watch⟩, ⟨discardsUnciphered.watch⟩, ⟨cleartextWithoutContext.watch⟩, ⟨containerCarriesNonCleartext.watch⟩, ⟨noContainerWithoutNeed.watch⟩, ⟨headerWithContainer.watch⟩, ⟨amfOpensContainer.watch⟩, ⟨nullCipheringNewPlmnDeletes.watch⟩, ⟨homeProtectsContainers.watch⟩, ⟨ueMacsContainers.watch⟩]
  scenario := cipheringScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
