import FiveG.Nas.General.Features
import FiveG.Nas.Story

/-! The subjects of time synchronization, RACS, NB-N1 and WB-N1 timers, AKMA and UAV (24.501 4.15 to 4.22) -/
namespace FiveG.Nas

def genFeatures0Scenario : List Event :=
  story 1000 "Fea0r0c0" (know [isUe, gets5gClock] ++ on ueForwardsTiming [forwardsClockToDstt] ++ ends)
  ++ story 1100 "Fea0r0c1" (know [isUe, gptpFromSession] ++ on ueForwardsTiming [forwardsGptpToDstt] ++ ends)
  ++ story 1200 "Fea0r0c2" (know [isUe, gptpFromDstt] ++ on ueForwardsTiming [forwardsGptpToSession] ++ ends)
  ++ story 1300 "Fea0r1c0" (know [isUe] ++ on ueTscSession [] [tscToEps] ++ ends)
  ++ story 1400 "Fea0r2c0" (know [isUe] ++ on ueAsksTscSession [indicatesPmicSupport] ++ ends)
  ++ story 1500 "Fea0r2c1" (know [isUe, ethernetSession] ++ on ueAsksTscSession [givesDsttMac] ++ ends)
  ++ story 1600 "Fea0r2c2" (know [isUe, residenceKnown] ++ on ueAsksTscSession [givesResidenceTime] ++ ends)
  ++ story 1700 "Fea0r3c0" (know [isUe] ++ on ueGetsPmic [forwardsPmicToDstt] ++ ends)
  ++ story 1800 "Fea0r4c0" (know [isNetwork] ++ on smfGetsPmic [smfPmicAs23502] ++ ends)
  ++ story 1900 "Fea0r5c0" (know [isUe] ++ lack [racsN1Nb] ++ on ueUsesRacs [racsBitSet] ++ ends)
  ++ story 2000 "Fea0r5c1" (know [isUe, racsInitial, racsIdKnown] ++ lack [racsN1Nb] ++ on ueUsesRacs [racsGivesId] ++ ends)
  ++ story 2100 "Fea0r5c2" (know [isUe, racsNewTa, racsIdKnown] ++ lack [racsN1Nb] ++ on ueUsesRacs [racsGivesId] ++ ends)
  ++ story 2200 "Fea0r5c3" (know [isUe, racsBothKinds] ++ lack [racsN1Nb] ++ on ueUsesRacs [racsPrefersNetworkId] ++ ends)
  ++ story 2300 "Fea0r5c4" (know [isUe, racsConfigChanged] ++ lack [racsN1Nb] ++ on ueUsesRacs [racsUpdates] ++ ends)
  ++ story 2400 "Fea0r5c5" (know [isUe, racsConfigChanged, racsIdKnown] ++ lack [racsN1Nb] ++ on ueUsesRacs [racsGivesId] ++ ends)
  ++ story 2500 "Fea0r6c0" (know [isUe, racsN1Nb] ++ on ueUsesRacs [] [racsUsesRacs] ++ ends)
  ++ story 2600 "Fea0r7c0" (know [isUe] ++ on ueGetsRacsId [racsStoresId] ++ ends)

def genFeatures0Subject : Subject where
  title := "Time synchronization, RACS, NB-N1 and WB-N1 timers, AKMA and UAV, part 1"
  members := [⟨forwardsTiming.watch⟩, ⟨noTscToEps.watch⟩, ⟨givesPortInformation.watch⟩, ⟨forwardsPmic.watch⟩, ⟨smfHandlesPmic.watch⟩, ⟨racsInRequest.watch⟩, ⟨noRacsInNbOrNon3gpp.watch⟩, ⟨storesRacsId.watch⟩]
  scenario := genFeatures0Scenario
  together := Or.inr (by decide +kernel)

def genFeatures1Scenario : List Event :=
  story 1000 "Fea1r0c0" (know [isUe] ++ on ueInEquivalentRacs [] [racsUsesForeignId] ++ ends)
  ++ story 1100 "Fea1r1c0" (know [isUe] ++ on ueGetsRacsDeletion [racsDeletesNetworkIds] ++ ends)
  ++ story 1200 "Fea1r1c1" (know [isUe, manufacturerIdKnown] ++ on ueGetsRacsDeletion [racsGivesManufacturerId] ++ ends)
  ++ story 1300 "Fea1r2c0" (know [isNetwork] ++ on nwUsesRacs [racsAssignsId] ++ ends)
  ++ story 1400 "Fea1r2c1" (know [isNetwork] ++ on nwUsesRacs [racsAsksDeletion] ++ ends)
  ++ story 1500 "Fea1r2c2" (know [isNetwork] ++ on nwUsesRacs [racsAsksPei] ++ ends)
  ++ story 1600 "Fea1r3c0" (know [isUe, timerOfUeMm, usingNbN1] ++ on nasTimerStarts [timerPlus240Ue] ++ ends)
  ++ story 1700 "Fea1r3c1" (know [isUe, timerOfUeSm, usingNbN1] ++ on nasTimerStarts [timerPlus180Ue] ++ ends)
  ++ story 1800 "Fea1r3c2" (know [isUe, timerOfUeMm, ceModeBUnrestricted] ++ lack [ceModeBNotYetFree, usingNbN1] ++ on nasTimerStarts [timerCeUeMm] ++ ends)
  ++ story 1900 "Fea1r3c3" (know [isUe, timerOfUeSm, ceModeBUnrestricted] ++ lack [ceModeBNotYetFree, usingNbN1] ++ on nasTimerStarts [timerCeUeSm] ++ ends)
  ++ story 2000 "Fea1r4c0" (know [isNetwork, timerOfAmf, usingNbN1] ++ on nasTimerStarts [timerPlus240Amf] ++ ends)
  ++ story 2100 "Fea1r4c1" (know [isNetwork, timerOfSmf, usingNbN1] ++ on nasTimerStarts [timerPlus180Smf] ++ ends)
  ++ story 2200 "Fea1r4c2" (know [isNetwork, timerOfAmf, ceModeBUnrestricted] ++ lack [usingNbN1] ++ on nasTimerStarts [timerCeAmf] ++ ends)
  ++ story 2300 "Fea1r4c3" (know [isNetwork, timerOfSmf, extendedTimerIndicated] ++ lack [usingNbN1] ++ on nasTimerStarts [timerCeSmf] ++ ends)
  ++ story 2400 "Fea1r5c0" (know [isUe, timerOfUeMm, ceModeBNotYetFree] ++ on nasTimerStarts [] [timerCeUeMm] ++ ends)
  ++ story 2500 "Fea1r5c1" (know [isUe, timerOfUeSm, ceModeBNotYetFree] ++ on nasTimerStarts [] [timerCeUeSm] ++ ends)
  ++ story 2600 "Fea1r6c0" (know [isUe] ++ on nasTimerRuns [] [recomputesTimer] ++ ends)
  ++ story 2700 "Fea1r7c0" (know [isNetwork] ++ on amfLearnsCeB [storesCeB] ++ ends)

def genFeatures1Subject : Subject where
  title := "Time synchronization, RACS, NB-N1 and WB-N1 timers, AKMA and UAV, part 2"
  members := [⟨noRacsIdInEquivalents.watch⟩, ⟨deletesRacsIds.watch⟩, ⟨mayRacsNetwork.watch⟩, ⟨nasTimerValues.watch⟩, ⟨nwTimerValues.watch⟩, ⟨noCeTimerTooEarly.watch⟩, ⟨timerFixedPerProcedure.watch⟩, ⟨storesCeModeB.watch⟩]
  scenario := genFeatures1Scenario
  together := Or.inr (by decide +kernel)

def genFeatures2Scenario : List Event :=
  story 1000 "Fea2r0c0" (know [isUe, kausfValid] ++ lack [authOngoing] ++ on ueAkmaRequest [derivesAkma] ++ ends)
  ++ story 1100 "Fea2r0c1" (know [isUe, authOngoing] ++ on ueAkmaRequest [derivesAkmaAfterAuth] ++ ends)
  ++ story 1200 "Fea2r1c0" (know [isUe] ++ on ueKausfChanges [tellsUpperKausf] ++ ends)
  ++ story 1300 "Fea2r2c0" (know [isUe] ++ on ueUas [supportsUuaa] ++ ends)
  ++ story 1400 "Fea2r2c1" (know [isUe, wantsUasLater] ++ lack [sgcOnNon3gpp] ++ on ueUas [registersForUas] ++ ends)
  ++ story 1500 "Fea2r3c0" (know [isUe, registersForUasServices] ++ lack [sgcOnNon3gpp] ++ on ueUas [givesUavId] ++ ends)
  ++ story 1600 "Fea2r3c1" (know [isUe, asksUssSession, ussAddressGiven] ++ lack [sgcOnNon3gpp] ++ on ueUas [givesUssAddress] ++ ends)
  ++ story 1700 "Fea2r3c2" (know [isUe, authorizesC2, flightAuthGiven] ++ lack [sgcOnNon3gpp] ++ on ueUas [givesFlightAuth] ++ ends)
  ++ story 1800 "Fea2r4c0" (know [isUe, sgcOnNon3gpp] ++ on ueUas [] [givesUavId] ++ ends)
  ++ story 1900 "Fea2r5c0" (know [isNetwork, noUavIdUuaaMm] ++ on amfUas [acceptsMarksNoUas] ++ ends)
  ++ story 2000 "Fea2r5c1" (know [isNetwork, uuaaMmReauthFails] ++ on amfUas [asksSmfReleaseUas] ++ ends)
  ++ story 2100 "Fea2r6c0" (know [isNetwork, noUavIdUuaaMm] ++ on amfUas [acceptsWithoutUavId] ++ ends)
  ++ story 2200 "Fea2r6c1" (know [isNetwork] ++ on amfUas [triggersUuaaMm] ++ ends)
  ++ story 2300 "Fea2r6c2" (know [isNetwork, uuaaMmReauthFails] ++ on amfUas [deregistersForUas] ++ ends)
  ++ story 2400 "Fea2r6c3" (know [isNetwork, uasAuthRevoked] ++ on amfUas [deregistersForUas] ++ ends)
  ++ story 2500 "Fea2r6c4" (know [isNetwork] ++ on amfUas [startsUavReauth] ++ ends)
  ++ story 2600 "Fea2r7c0" (know [isNetwork, sgcOnNon3gpp] ++ on amfUas [] [uuaaOverNon3gpp] ++ ends)

def genFeatures2Subject : Subject where
  title := "Time synchronization, RACS, NB-N1 and WB-N1 timers, AKMA and UAV, part 3"
  members := [⟨providesAkma.watch⟩, ⟨tellsKausfChange.watch⟩, ⟨uasUeDemands.watch⟩, ⟨uasUeGives.watch⟩, ⟨noUavIdOverNon3gpp.watch⟩, ⟨amfUasDemands.watch⟩, ⟨amfUasOptions.watch⟩, ⟨noUuaaOverNon3gpp.watch⟩]
  scenario := genFeatures2Scenario
  together := Or.inr (by decide +kernel)

def genFeatures3Scenario : List Event :=
  story 1000 "Fea3r0c0" (know [isNetwork, uuaaSmRequiredNoId] ++ on smfUas [rejectsUasSession] ++ ends)
  ++ story 1100 "Fea3r0c1" (know [isNetwork, uuaaSmReauthFails] ++ on smfUas [releasesUasSession] ++ ends)
  ++ story 1200 "Fea3r0c2" (know [isNetwork, uasAuthRevoked] ++ on smfUas [releasesUasSession] ++ ends)
  ++ story 1300 "Fea3r0c3" (know [isNetwork, pairingRevokedCommon] ++ on smfUas [disablesC2] ++ ends)
  ++ story 1400 "Fea3r0c4" (know [isNetwork, pairingRevokedSeparate] ++ on smfUas [releasesUasSession] ++ ends)
  ++ story 1500 "Fea3r1c0" (know [isNetwork] ++ on smfUas [triggersUuaaSm] ++ ends)
  ++ story 1600 "Fea3r1c1" (know [isNetwork] ++ on smfUas [startsUavReauth] ++ ends)
  ++ story 1700 "Fea3r2c0" (know [isUe] ++ on ueHasNtz [givesLowerNtz] ++ ends)

def genFeatures3Subject : Subject where
  title := "Time synchronization, RACS, NB-N1 and WB-N1 timers, AKMA and UAV, part 4"
  members := [⟨smfUasDemands.watch⟩, ⟨smfUasOptions.watch⟩, ⟨givesNtz.watch⟩]
  scenario := genFeatures3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
