import FiveG.Nas.State.Coordination
import FiveG.Nas.Story

/-! The subjects of: The coordination of 5GMM with 5GSM and with EMM, the access technology restrictions, and the choice of domain by the usage setting (24.501 4.2, 4.2A, 4.3, 5.1.4). Then the rules about the same cause that never meet. -/
namespace FiveG.Nas

def coordination0Scenario : List Event :=
  story 1000 "Coordination0r0c0" (know [isUe] ++ lack [with5gmmContext] ++ on wantsSmProcedure [] [startsSmProcedure] ++ ends)
  ++ story 1100 "Coordination0r1c0" (know [isUe] ++ lack [procedureCarries5gsm, userPlaneRequestWithoutStatus] ++ on during5gmm [] [sends5gsm] ++ ends)
  ++ story 1200 "Coordination0r1c1" (know [isUe] ++ lack [procedureCarries5gsm, sessionNotAsked] ++ on during5gmm [] [sends5gsm] ++ ends)
  ++ story 1300 "Coordination0r1n" (know [isNetwork] ++ lack [procedureCarries5gsm, userPlaneRequestWithoutStatus] ++ on during5gmm [] [sends5gsm] ++ ends)
  ++ story 1400 "Coordination0r2c0" (know [isUe, procedureCarries5gsm] ++ on during5gmm [runsBothInParallel] ++ ends)
  ++ story 1500 "Coordination0r2n" (know [isNetwork, procedureCarries5gsm] ++ on during5gmm [runsBothInParallel] ++ ends)
  ++ story 1600 "Coordination0r3c0" (know [isUe, procedureCarries5gsm] ++ on during5gmm [] [failsMmWithSm] ++ ends)
  ++ story 1700 "Coordination0r3n" (know [isNetwork, procedureCarries5gsm] ++ on during5gmm [] [failsMmWithSm] ++ ends)
  ++ story 1800 "Coordination0r4c0" (know [isUe, userPlaneRequestWithoutStatus, sessionNotAsked] ++ on during5gmm [sends5gsm] ++ ends)
  ++ story 1900 "Coordination0r4n" (know [isNetwork, userPlaneRequestWithoutStatus, sessionNotAsked] ++ on during5gmm [sends5gsm] ++ ends)
  ++ story 2000 "Coordination0r5c0" (know [isNetwork, targetOutsideArea] ++ lack [registrationCompleted] ++ on handoverOutsideArea [] [sends5gsm] ++ ends)
  ++ story 2100 "Coordination0r6c0" (know [isUe, completeSent] ++ lack [connectionReleased5gsm, hasEmergencySession] ++ on releasesAfterSor [] [sends5gsm] ++ ends)

def coordination0Subject : Subject where
  title := "The coordination of 5GMM with 5GSM and with EMM, the access technology restrictions, and the choice of domain by the usage setting, part 1"
  members := [⟨smNeedsContext.watch⟩, ⟨mmSuspendsSm.watch⟩, ⟨smRunsBeside.watch⟩, ⟨mmOutlivesSm.watch⟩, ⟨smMayGoOn.watch⟩, ⟨smWaitsForRegistration.watch⟩, ⟨smWaitsForRelease.watch⟩]
  scenario := coordination0Scenario
  together := Or.inr (by decide +kernel)

def coordination1Scenario : List Event :=
  story 1000 "Coordination1r0c0" (know [isUe, sessionTied] ++ lack [byReachability, answersSuchMessage, movesSession, answersMaRequest] ++ on delivers5gsm [usesSessionAccess] ++ ends)
  ++ story 1100 "Coordination1r0c1" (know [isUe, answersMaRequest] ++ on delivers5gsm [usesSameAccess] ++ ends)
  ++ story 1200 "Coordination1r0n" (know [isNetwork, sessionTied] ++ lack [byReachability, answersSuchMessage, movesSession, answersMaRequest] ++ on delivers5gsm [usesSessionAccess] ++ ends)
  ++ story 1300 "Coordination1r1c0" (know [isUe, sessionTied] ++ lack [byReachability, answersSuchMessage, movesSession, answersMaRequest] ++ on delivers5gsm [] [usesOtherAccess] ++ ends)
  ++ story 1400 "Coordination1r1n" (know [isNetwork, sessionTied] ++ lack [byReachability, answersSuchMessage, movesSession, answersMaRequest] ++ on delivers5gsm [] [usesOtherAccess] ++ ends)
  ++ story 1500 "Coordination1r2c0" (know [isNetwork, byReachability] ++ on delivers5gsm [uses3gpp] ++ ends)
  ++ story 1600 "Coordination1r3c0" (know [isUe, movesSession] ++ on delivers5gsm [usesTargetAccess] ++ ends)
  ++ story 1700 "Coordination1r4c0" (know [isUe, answersSuchMessage] ++ on delivers5gsm [answersOver3gpp] ++ ends)
  ++ story 1800 "Coordination1r4c1" (know [isUe, answersSuchMessage, connectedOverNon] ++ on delivers5gsm [answersOverNon] ++ ends)
  ++ story 1900 "Coordination1r5c0" (know [isUe, answersSuchMessage] ++ lack [connectedOverNon] ++ on delivers5gsm [] [answersOverNon] ++ ends)
  ++ story 2000 "Coordination1r6c0" (know [isNetwork] ++ lack [subjectBySubscription, subjectByConfiguration] ++ on restrictsTechnologies [] [restrictsIt] ++ ends)
  ++ story 2100 "Coordination1r7c0" (know [isNetwork, subjectBySubscription] ++ on restrictsTechnologies [restrictsIt] ++ ends)
  ++ story 2200 "Coordination1r7c1" (know [isNetwork, subjectByConfiguration] ++ on restrictsTechnologies [restrictsIt] ++ ends)
  ++ story 2300 "Coordination1r8c0" (know [isUe] ++ on techListUpdated [givesTechList] ++ ends)

def coordination1Subject : Subject where
  title := "The coordination of 5GMM with 5GSM and with EMM, the access technology restrictions, and the choice of domain by the usage setting, part 2"
  members := [⟨smOverItsAccess.watch⟩, ⟨smNotElsewhere.watch⟩, ⟨smDownOver3gpp.watch⟩, ⟨smMovesOverTarget.watch⟩, ⟨smAnswerMay.watch⟩, ⟨smAnswerNotOverIdle.watch⟩, ⟨onlySubjectTechnologies.watch⟩, ⟨mayRestrictTechnologies.watch⟩, ⟨lowerLayersGetTechList.watch⟩]
  scenario := coordination1Scenario
  together := Or.inr (by decide +kernel)

def coordination2Scenario : List Event :=
  story 1000 "Coordination2r0c0" (know [isUe] ++ on selectsByTechnology [appliesTechList] ++ ends)
  ++ story 1100 "Coordination2r1c0" (know [isUe] ++ on techInfoComes [replacesTechEntry] ++ ends)
  ++ story 1200 "Coordination2r1c1" (know [isUe, forCurrentAndEquivalents] ++ on techInfoComes [dropsEquivalentEntries] ++ ends)
  ++ story 1300 "Coordination2r1c2" (know [isUe, forCurrentOnly] ++ on techInfoComes [dropsSharedEquivalentEntries] ++ ends)
  ++ story 1400 "Coordination2r1c3" (know [isUe, techListFull] ++ on techInfoComes [deletesOldestEntry] ++ ends)
  ++ story 1500 "Coordination2r2c0" (know [isUe, deadEntries, ueGoesOff] ++ on techListKept [dropsDeadEntries] ++ ends)
  ++ story 1600 "Coordination2r2c1" (know [isUe, deadEntries, usimGoes] ++ on techListKept [dropsDeadEntries] ++ ends)
  ++ story 1700 "Coordination2r2c2" (know [isUe, deadEntries, periodDue] ++ on techListKept [dropsDeadEntries] ++ ends)
  ++ story 1800 "Coordination2r2c3" (know [isUe, ueGoesOff] ++ lack [usimGoes] ++ on techListKept [keepsTechList] ++ ends)
  ++ story 1900 "Coordination2r2c4" (know [isUe, usimGoes] ++ on techListKept [dropsTechList] ++ ends)
  ++ story 2000 "Coordination2r2c5" (know [isUe] ++ on techListKept [holdsOneTechEntry, oneListForAll] ++ ends)
  ++ story 2100 "Coordination2r3c0" (know [isUe, ueGoesOff] ++ lack [usimGoes] ++ on techListKept [] [dropsTechList] ++ ends)
  ++ story 2200 "Coordination2r4c0" (know [isUe, imsOverNr] ++ on assessesSupport [deemsSupport3gpp] ++ ends)
  ++ story 2300 "Coordination2r4c1" (know [isUe, imsOverEutra] ++ on assessesSupport [deemsSupport3gpp] ++ ends)
  ++ story 2400 "Coordination2r4c2" (know [isUe, imsInEps] ++ on assessesSupport [deemsSupport3gpp] ++ ends)
  ++ story 2500 "Coordination2r4c3" (know [isUe, imsOverNon] ++ on assessesSupport [deemsSupportNon] ++ ends)
  ++ story 2600 "Coordination2r5c0" (know [isUe] ++ lack [imsOverNr, imsOverEutra, imsInEps] ++ on assessesSupport [] [deemsSupport3gpp] ++ ends)
  ++ story 2700 "Coordination2r5c1" (know [isUe] ++ lack [imsOverNon] ++ on assessesSupport [] [deemsSupportNon] ++ ends)
  ++ story 2800 "Coordination2r6c0" (know [isUe, noImsSupport] ++ on assessesVoice [deemsVoiceMissing] ++ ends)
  ++ story 2900 "Coordination2r6c1" (know [isUe, acceptDeniesVoice] ++ on assessesVoice [deemsVoiceMissing] ++ ends)
  ++ story 3000 "Coordination2r6c2" (know [isUe, acceptGrantsVoice, imsSilent] ++ on assessesVoice [deemsVoiceMissing] ++ ends)
  ++ story 3100 "Coordination2r6c3" (know [isUe, acceptGrantsVoice, imsUnavailable] ++ on assessesVoice [deemsVoiceMissing] ++ ends)
  ++ story 3200 "Coordination2r7c0" (know [isUe, acceptGrantsVoice, imsReady] ++ lack [noImsSupport, acceptDeniesVoice, imsSilent, imsUnavailable] ++ on assessesVoice [deemsVoiceAvailable] ++ ends)
  ++ story 3300 "Coordination2r8c0" (know [isUe] ++ on singleSetting [sharesSetting] ++ ends)

def coordination2Subject : Subject where
  title := "The coordination of 5GMM with 5GSM and with EMM, the access technology restrictions, and the choice of domain by the usage setting, part 3"
  members := [⟨techListApplied.watch⟩, ⟨storesTechEntry.watch⟩, ⟨keepsTechListClean.watch⟩, ⟨techListSurvivesOff.watch⟩, ⟨supportOfVoice.watch⟩, ⟨supportOfVoiceNot.watch⟩, ⟨voiceNotAvailable.watch⟩, ⟨voiceAvailable.watch⟩, ⟨oneUsageSetting.watch⟩]
  scenario := coordination2Scenario
  together := Or.inr (by decide +kernel)

def coordination3Scenario : List Event :=
  story 1000 "Coordination3r0c0" (know [isUe, voiceCentric, singleRegistration, noVoiceNgran, only3gpp] ++ lack [persistentSession] ++ on voiceMissing [disablesN1Gpp] ++ ends)
  ++ story 1100 "Coordination3r0c1" (know [isUe, voiceCentric, singleRegistration, noVoiceNgran, bothAccesses, noVoiceNon] ++ lack [persistentSession] ++ on voiceMissing [disablesN1Gpp] ++ ends)
  ++ story 1200 "Coordination3r0c2" (know [isUe, voiceCentric, singleRegistration, noVoiceNgran, only3gpp, persistentEnded] ++ on voiceMissing [disablesN1Gpp] ++ ends)
  ++ story 1300 "Coordination3r0c3" (know [isUe, voiceCentric, singleRegistration, noVoiceNgran, bothAccesses, noVoiceNon, persistentEnded] ++ on voiceMissing [disablesN1Gpp] ++ ends)
  ++ story 1400 "Coordination3r0c4" (know [isUe, voiceCentric, singleRegistration, noVoiceSatellite] ++ lack [persistentSession] ++ on voiceMissing [disablesSatellite] ++ ends)
  ++ story 1500 "Coordination3r0c5" (know [isUe, voiceCentric, singleRegistration, noVoiceSatellite, persistentEnded] ++ on voiceMissing [disablesSatellite] ++ ends)
  ++ story 1600 "Coordination3r0c6" (know [isUe, voiceCentric, singleRegistration, noVoiceNon, onlyNon] ++ on voiceMissing [disableN1Non] ++ ends)
  ++ story 1700 "Coordination3r1c0" (know [isUe, voiceCentric, singleRegistration, noVoiceNgran, bothAccesses] ++ lack [noVoiceNon, persistentSession] ++ on voiceMissing [disablesN1Gpp] ++ ends)
  ++ story 1800 "Coordination3r1c1" (know [isUe, voiceCentric, singleRegistration, noVoiceNgran, bothAccesses, persistentEnded] ++ lack [noVoiceNon] ++ on voiceMissing [disablesN1Gpp] ++ ends)
  ++ story 1900 "Coordination3r1c2" (know [isUe, voiceCentric, singleRegistration, noVoiceNon, bothAccesses, noVoiceNgran] ++ on voiceMissing [disableN1Non] ++ ends)
  ++ story 2000 "Coordination3r2c0" (know [isUe, voiceCentric, singleRegistration, noVoiceNgran, persistentSession] ++ lack [persistentEnded] ++ on voiceMissing [] [disablesN1Gpp] ++ ends)
  ++ story 2100 "Coordination3r2c1" (know [isUe, voiceCentric, singleRegistration, noVoiceSatellite, persistentSession] ++ lack [persistentEnded] ++ on voiceMissing [] [disablesSatellite] ++ ends)
  ++ story 2200 "Coordination3r3c0" (know [isUe, voiceCentric, singleRegistration] ++ on disablesForVoice [searchesEpc] ++ ends)
  ++ story 2300 "Coordination3r3c1" (know [isUe, voiceCentric, singleRegistration, epcCellThere] ++ on disablesForVoice [selectsVoiceDomain] ++ ends)
  ++ story 2400 "Coordination3r3c2" (know [isUe, voiceCentric, singleRegistration, epcCellNotFound] ++ on disablesForVoice [searchesVoiceRat] ++ ends)
  ++ story 2500 "Coordination3r4c0" (know [isUe, singleRegistration, noVoiceNgran, only3gpp] ++ lack [noVoiceNon, persistentSession] ++ on becomesVoiceCentric [disablesN1Gpp] ++ ends)
  ++ story 2600 "Coordination3r4c1" (know [isUe, singleRegistration, noVoiceNgran, only3gpp, persistentEnded] ++ lack [noVoiceNon] ++ on becomesVoiceCentric [disablesN1Gpp] ++ ends)
  ++ story 2700 "Coordination3r4c2" (know [isUe, singleRegistration, noVoiceSatellite] ++ on becomesVoiceCentric [disablesSatellite] ++ ends)
  ++ story 2800 "Coordination3r4c3" (know [isUe, singleRegistration, noVoiceNgran, noVoiceNon, bothAccesses] ++ lack [persistentSession] ++ on becomesVoiceCentric [disablesN1Gpp, disableN1Non] ++ ends)
  ++ story 2900 "Coordination3r4c4" (know [isUe, singleRegistration, noVoiceNgran, noVoiceNon, bothAccesses, persistentEnded] ++ on becomesVoiceCentric [disablesN1Gpp, disableN1Non] ++ ends)
  ++ story 3000 "Coordination3r4c5" (know [isUe, singleRegistration, noVoiceNgran, noVoiceNon, only3gpp] ++ lack [persistentSession] ++ on becomesVoiceCentric [disablesN1Gpp] ++ ends)
  ++ story 3100 "Coordination3r4c6" (know [isUe, singleRegistration, noVoiceNgran, noVoiceNon, only3gpp, persistentEnded] ++ on becomesVoiceCentric [disablesN1Gpp] ++ ends)
  ++ story 3200 "Coordination3r4c7" (know [isUe, singleRegistration, noVoiceNgran, noVoiceNon, onlyNon] ++ on becomesVoiceCentric [disableN1Non] ++ ends)
  ++ story 3300 "Coordination3r4c8" (know [isUe, singleRegistration, noVoiceNon, onlyNon] ++ lack [noVoiceNgran] ++ on becomesVoiceCentric [disableN1Non] ++ ends)
  ++ story 3400 "Coordination3r5c0" (know [isUe, singleRegistration, noVoiceNgran, persistentSession] ++ lack [persistentEnded] ++ on becomesVoiceCentric [] [disablesN1Gpp] ++ ends)
  ++ story 3500 "Coordination3p0x1" (know [isUe, voiceCentric, singleRegistration, noVoiceNgran, only3gpp, bothAccesses] ++ lack [persistentSession, noVoiceNon] ++ on voiceMissing [disablesN1Gpp] ++ ends)

def coordination3Subject : Subject where
  title := "The coordination of 5GMM with 5GSM and with EMM, the access technology restrictions, and the choice of domain by the usage setting, part 4"
  members := [⟨voiceCentricLeavesN1.watch⟩, ⟨voiceCentricMayLeaveN1.watch⟩, ⟨voiceCentricWaits.watch⟩, ⟨voiceSearchesCell.watch⟩, ⟨onVoiceCentric.watch⟩, ⟨onVoiceCentricWaits.watch⟩]
  scenario := coordination3Scenario
  together := Or.inr (by decide +kernel)

def coordination4Scenario : List Event :=
  story 1000 "Coordination4r0c0" (know [isUe, n1OffFor3gppVoice] ++ on becomesDataCentric [enablesN1For3gpp] ++ ends)
  ++ story 1100 "Coordination4r0c1" (know [isUe, n1OffForNonVoice] ++ on becomesDataCentric [enablesN1Non] ++ ends)
  ++ story 1200 "Coordination4r0c2" (know [isUe, satOffForVoice] ++ on becomesDataCentric [enablesSat] ++ ends)
  ++ story 1300 "Coordination4r1c0" (know [isUe, singleRegistration, voiceCentric, noVoiceNgran, only3gpp] ++ lack [noVoiceNon] ++ on voiceAvailabilitySet [disablesN1Gpp] ++ ends)
  ++ story 1400 "Coordination4r1c1" (know [isUe, singleRegistration, voiceCentric, noVoiceSatellite] ++ on voiceAvailabilitySet [disablesSatellite] ++ ends)
  ++ story 1500 "Coordination4r1c2" (know [isUe, singleRegistration, voiceCentric, noVoiceNon, onlyNon] ++ lack [noVoiceNgran] ++ on voiceAvailabilitySet [disableN1Non] ++ ends)
  ++ story 1600 "Coordination4r1c3" (know [isUe, singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, bothAccesses] ++ lack [persistentSession] ++ on voiceAvailabilitySet [disablesN1Gpp, disableN1Non] ++ ends)
  ++ story 1700 "Coordination4r1c4" (know [isUe, singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, bothAccesses, persistentEnded] ++ on voiceAvailabilitySet [disablesN1Gpp, disableN1Non] ++ ends)
  ++ story 1800 "Coordination4r1c5" (know [isUe, singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, only3gpp] ++ lack [persistentSession] ++ on voiceAvailabilitySet [disablesN1Gpp] ++ ends)
  ++ story 1900 "Coordination4r1c6" (know [isUe, singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, only3gpp, persistentEnded] ++ on voiceAvailabilitySet [disablesN1Gpp] ++ ends)
  ++ story 2000 "Coordination4r1c7" (know [isUe, singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, onlyNon] ++ on voiceAvailabilitySet [disableN1Non] ++ ends)
  ++ story 2100 "Coordination4r2c0" (know [isUe, singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, persistentSession] ++ lack [persistentEnded] ++ on voiceAvailabilitySet [] [disablesN1Gpp] ++ ends)
  ++ story 2200 "Coordination4r3c0" (know [isUe, noRetryInS1] ++ on toS1AfterReject [follows4324] ++ ends)
  ++ story 2300 "Coordination4r4c0" (know [isUe] ++ on isCapableOfBoth [oneRegistration] ++ ends)
  ++ story 2400 "Coordination4r5c0" (know [isUe] ++ on notRegisteredGpp [entersEmm emmDeregistered, enters deregistered] ++ ends)
  ++ story 2500 "Coordination4r6c0" (know [isUe, areaAllowsService] ++ lack [areaDeniesService] ++ on registersInN1 [enters registeredNormal] ++ ends)
  ++ story 2600 "Coordination4r6c1" (know [isUe, areaDeniesService] ++ lack [areaAllowsService] ++ on registersInN1 [enters registeredNonAllowed] ++ ends)
  ++ story 2700 "Coordination4r6c2" (know [isUe] ++ on registersInN1 [entersEmm "EMM-REGISTERED.NO-CELL-AVAILABLE"] ++ ends)
  ++ story 2800 "Coordination4r6c3" (know [isUe, networkSupportsN26] ++ on registersInN1 [resetsGppCounter, resetsAttachCounter] ++ ends)
  ++ story 2900 "Coordination4r7c0" (know [isUe] ++ on registersInS1 [enters noCellAvailable, entersEmm "EMM-REGISTERED.NORMAL-SERVICE"] ++ ends)
  ++ story 3000 "Coordination4r7c1" (know [isUe, networkSupportsN26] ++ on registersInS1 [resetsGppCounter] ++ ends)
  ++ story 3100 "Coordination4r7c2" (know [isUe, networkSupportsN26, afterAttach] ++ on registersInS1 [resetsAttachCounter] ++ ends)
  ++ story 3200 "Coordination4r7c3" (know [isUe, networkSupportsN26, afterTau] ++ on registersInS1 [resetsTauCounter] ++ ends)

def coordination4Subject : Subject where
  title := "The coordination of 5GMM with 5GSM and with EMM, the access technology restrictions, and the choice of domain by the usage setting, part 5"
  members := [⟨onDataCentric.watch⟩, ⟨onVoiceAvailability.watch⟩, ⟨onVoiceAvailabilityWaits.watch⟩, ⟨afterRejectInS1.watch⟩, ⟨oneCommonRegistration.watch⟩, ⟨unregisteredInBoth.watch⟩, ⟨registeredInN1.watch⟩, ⟨registeredInS1.watch⟩]
  scenario := coordination4Scenario
  together := Or.inr (by decide +kernel)

def coordination5Scenario : List Event :=
  story 1000 "Coordination5r0c0" (know [isUe, networkSupportsN26, areaAllowsService] ++ lack [areaDeniesService] ++ on movesToN1 [enters registeredNormal] ++ ends)
  ++ story 1100 "Coordination5r0c1" (know [isUe, networkSupportsN26, areaDeniesService] ++ lack [areaAllowsService] ++ on movesToN1 [enters registeredNonAllowed] ++ ends)
  ++ story 1200 "Coordination5r0c2" (know [isUe, networkSupportsN26] ++ on movesToN1 [entersEmm "EMM-REGISTERED.NO-CELL-AVAILABLE", updatesMobilityGpp] ++ ends)
  ++ story 1300 "Coordination5r0c3" (know [isUe, movesIdle, registeredNormalS1] ++ lack [networkSupportsN26] ++ on movesToN1 [enters registeredNormal, entersEmm "EMM-REGISTERED.NO-CELL-AVAILABLE", updatesMobilityGpp] ++ ends)
  ++ story 1400 "Coordination5r0c4" (know [isUe, movesIdle, registeredEmergencyS1] ++ lack [networkSupportsN26] ++ on movesToN1 [registersEmergencyN1] ++ ends)
  ++ story 1500 "Coordination5r1c0" (know [isUe, networkSupportsN26] ++ lack [epsSessionActive, emmWithoutPdn] ++ on movesToS1 [enters deregistered, entersEmm emmDeregistered, attachesEps] ++ ends)
  ++ story 1600 "Coordination5r1c1" (know [isUe, networkSupportsN26, emmWithoutPdn] ++ lack [epsSessionActive] ++ on movesToS1 [entersEmm "EMM-REGISTERED.NORMAL-SERVICE", enters noCellAvailable, startsTau] ++ ends)
  ++ story 1700 "Coordination5r1c2" (know [isUe, networkSupportsN26, epsSessionActive] ++ on movesToS1 [entersEmm "EMM-REGISTERED.NORMAL-SERVICE", enters noCellAvailable, startsTau] ++ ends)
  ++ story 1800 "Coordination5r1c3" (know [isUe, movesIdle] ++ lack [networkSupportsN26] ++ on movesToS1 [follows4823] ++ ends)

def coordination5Subject : Subject where
  title := "The coordination of 5GMM with 5GSM and with EMM, the access technology restrictions, and the choice of domain by the usage setting, part 6"
  members := [⟨fromS1ToN1.watch⟩, ⟨fromN1ToS1.watch⟩]
  scenario := coordination5Scenario
  together := Or.inr (by decide +kernel)

theorem mmSuspendsSm_or_smRunsBeside : Apart mmSuspendsSm smRunsBeside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mmSuspendsSm_or_mmOutlivesSm : Apart mmSuspendsSm mmOutlivesSm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mmSuspendsSm_or_smMayGoOn : Apart mmSuspendsSm smMayGoOn := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smRunsBeside_or_mmOutlivesSm : Apart smRunsBeside mmOutlivesSm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smRunsBeside_or_smMayGoOn : Apart smRunsBeside smMayGoOn := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mmOutlivesSm_or_smMayGoOn : Apart mmOutlivesSm smMayGoOn := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smOverItsAccess_or_smNotElsewhere : Apart smOverItsAccess smNotElsewhere := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smOverItsAccess_or_smDownOver3gpp : Apart smOverItsAccess smDownOver3gpp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smOverItsAccess_or_smMovesOverTarget : Apart smOverItsAccess smMovesOverTarget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smOverItsAccess_or_smAnswerMay : Apart smOverItsAccess smAnswerMay := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smOverItsAccess_or_smAnswerNotOverIdle : Apart smOverItsAccess smAnswerNotOverIdle := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smNotElsewhere_or_smDownOver3gpp : Apart smNotElsewhere smDownOver3gpp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smNotElsewhere_or_smMovesOverTarget : Apart smNotElsewhere smMovesOverTarget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smNotElsewhere_or_smAnswerMay : Apart smNotElsewhere smAnswerMay := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smNotElsewhere_or_smAnswerNotOverIdle : Apart smNotElsewhere smAnswerNotOverIdle := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smMovesOverTarget_or_smAnswerMay : Apart smMovesOverTarget smAnswerMay := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smMovesOverTarget_or_smAnswerNotOverIdle : Apart smMovesOverTarget smAnswerNotOverIdle := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smAnswerMay_or_smAnswerNotOverIdle : Apart smAnswerMay smAnswerNotOverIdle := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onlySubjectTechnologies_or_mayRestrictTechnologies : Apart onlySubjectTechnologies mayRestrictTechnologies := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsTechListClean_or_techListSurvivesOff : Apart keepsTechListClean techListSurvivesOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem supportOfVoice_or_supportOfVoiceNot : Apart supportOfVoice supportOfVoiceNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem voiceNotAvailable_or_voiceAvailable : Apart voiceNotAvailable voiceAvailable := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def voiceCentricLeavesN1_with_voiceCentricMayLeaveN1 : Agree voiceCentricLeavesN1 voiceCentricMayLeaveN1 := ⟨{ facts := [(voiceCentric, true), (singleRegistration, true), (noVoiceNgran, true), (only3gpp, true), (bothAccesses, true), (persistentSession, false), (noVoiceNon, false)], deed := disablesN1Gpp, done := true }, by decide +kernel⟩
theorem voiceCentricLeavesN1_or_voiceCentricWaits : Apart voiceCentricLeavesN1 voiceCentricWaits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem voiceCentricMayLeaveN1_or_voiceCentricWaits : Apart voiceCentricMayLeaveN1 voiceCentricWaits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onVoiceCentric_or_onVoiceCentricWaits : Apart onVoiceCentric onVoiceCentricWaits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onVoiceAvailability_or_onVoiceAvailabilityWaits : Apart onVoiceAvailability onVoiceAvailabilityWaits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
