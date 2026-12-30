import FiveG.Nas.General.NonThreeGpp
import FiveG.Nas.Story

/-! The subjects of nAS over non-3GPP access (24.501 4.7) -/
namespace FiveG.Nas

def genNonThreeGpp0Scenario : List Event :=
  story 1000 "Non0r0c0" (know [isUe, asConnectionUp] ++ on ueOverNon3gpp [considersN1Up] ++ ends)
  ++ story 1100 "Non0r0c1" (know [isUe, asConnectionUp, idleRegisteredNon3gpp] ++ on ueOverNon3gpp [serviceRequestNon3gpp] ++ ends)
  ++ story 1200 "Non0r0c2" (know [isUe, plmnChangeNon3gpp] ++ on ueOverNon3gpp [registersAnewNon3gpp] ++ ends)
  ++ story 1300 "Non0r1c0" (know [isUe, asConnectionUp, idleRegisteredNon3gpp, pendingDataNon3gpp] ++ on ueOverNon3gpp [namesSessionsToResume] ++ ends)
  ++ story 1400 "Non0r2c0" (know [isUe] ++ on ueOverNon3gpp [] [updatesForAreaNon3gpp] ++ ends)
  ++ story 1500 "Non0r2c1" (know [isUe] ++ on ueOverNon3gpp [] [periodicNon3gpp] ++ ends)
  ++ story 1600 "Non0r2c2" (know [isUe] ++ on ueOverNon3gpp [] [allowedStatusNon3gpp] ++ ends)
  ++ story 1700 "Non0r2c3" (know [isUe] ++ on ueOverNon3gpp [] [pagingRestrictionNon3gpp] ++ ends)
  ++ story 1800 "Non0r2c4" (know [isUe] ++ on ueOverNon3gpp [] [eCallInactivityNon3gpp] ++ ends)
  ++ story 1900 "Non0r2c5" (know [isUe] ++ on ueOverNon3gpp [] [micoNon3gpp] ++ ends)
  ++ story 2000 "Non0r2c6" (know [isUe] ++ on ueOverNon3gpp [] [ciotNon3gpp] ++ ends)
  ++ story 2100 "Non0r2c7" (know [isUe] ++ on ueOverNon3gpp [] [uacNon3gpp] ++ ends)
  ++ story 2200 "Non0r2c8" (know [isUe] ++ on ueOverNon3gpp [] [partialNon3gpp] ++ ends)
  ++ story 2300 "Non0r2c9" (know [isUe] ++ on ueOverNon3gpp [] [disasterNon3gpp] ++ ends)
  ++ story 2400 "Non0r2c10" (know [isUe] ++ on ueOverNon3gpp [] [modesNon3gpp] ++ ends)
  ++ story 2500 "Non0r2c11" (know [isUe] ++ on ueOverNon3gpp [] [ladnNon3gpp] ++ ends)
  ++ story 2600 "Non0r2c12" (know [isUe] ++ on ueOverNon3gpp [] [drxNon3gpp] ++ ends)
  ++ story 2700 "Non0r2c13" (know [isUe] ++ on ueOverNon3gpp [] [racsNon3gpp] ++ ends)
  ++ story 2800 "Non0r2c14" (know [isUe] ++ on ueOverNon3gpp [] [cagNon3gpp] ++ ends)
  ++ story 2900 "Non0r2c15" (know [isUe] ++ on ueOverNon3gpp [] [unavailabilityNon3gpp] ++ ends)
  ++ story 3000 "Non0r2c16" (know [isUe] ++ on ueOverNon3gpp [] [atucNon3gpp] ++ ends)
  ++ story 3100 "Non0r2c17" (know [isUe] ++ on ueOverNon3gpp [] [rejectsPagingNon3gpp] ++ ends)
  ++ story 3200 "Non0r2c18" (know [isUe] ++ on ueOverNon3gpp [] [rateControlNon3gpp] ++ ends)
  ++ story 3300 "Non0r2c19" (know [isUe] ++ on ueOverNon3gpp [] [cause82Non3gpp] ++ ends)
  ++ story 3400 "Non0r2c20" (know [isUe] ++ on ueOverNon3gpp [] [mbsNon3gpp] ++ ends)
  ++ story 3500 "Non0r2c21" (know [isUe] ++ on ueOverNon3gpp [] [redundantNon3gpp] ++ ends)
  ++ story 3600 "Non0r3c0" (know [isNetwork] ++ on nwOverNon3gpp [] [pagesNon3gpp] ++ ends)
  ++ story 3700 "Non0r3c1" (know [isNetwork, requestOverNon3gpp] ++ on nwOverNon3gpp [] [deletesPagingRestriction] ++ ends)
  ++ story 3800 "Non0r3c2" (know [isNetwork, requestOverNon3gpp] ++ on nwOverNon3gpp [] [stopsRestrictingPaging] ++ ends)
  ++ story 3900 "Non0r3c3" (know [isNetwork] ++ lack [non3gppIsWireline] ++ on nwOverNon3gpp [] [serviceAreaNon3gpp] ++ ends)
  ++ story 4000 "Non0r3c4" (know [isNetwork] ++ on nwOverNon3gpp [] [releasesN1Non3gpp] ++ ends)
  ++ story 4100 "Non0r3c5" (know [isNetwork] ++ on nwOverNon3gpp [] [areaListNon3gpp] ++ ends)
  ++ story 4200 "Non0r3c6" (know [isNetwork] ++ on nwOverNon3gpp [] [ladnNon3gpp] ++ ends)
  ++ story 4300 "Non0r3c7" (know [isNetwork] ++ on nwOverNon3gpp [] [drxNon3gpp] ++ ends)
  ++ story 4400 "Non0r3c8" (know [isNetwork] ++ on nwOverNon3gpp [] [micoNon3gpp] ++ ends)
  ++ story 4500 "Non0r3c9" (know [isNetwork] ++ on nwOverNon3gpp [] [ciotNon3gpp] ++ ends)
  ++ story 4600 "Non0r3c10" (know [isNetwork] ++ on nwOverNon3gpp [] [racsNon3gpp] ++ ends)
  ++ story 4700 "Non0r3c11" (know [isNetwork] ++ on nwOverNon3gpp [] [cagNon3gpp] ++ ends)
  ++ story 4800 "Non0r3c12" (know [isNetwork] ++ on nwOverNon3gpp [] [partialNon3gpp] ++ ends)
  ++ story 4900 "Non0r3c13" (know [isNetwork] ++ on nwOverNon3gpp [] [unavailabilityNon3gpp] ++ ends)
  ++ story 5000 "Non0r3c14" (know [isNetwork] ++ on nwOverNon3gpp [] [disasterNon3gpp] ++ ends)
  ++ story 5100 "Non0r3c15" (know [isNetwork] ++ on nwOverNon3gpp [] [eCallInactivityNon3gpp] ++ ends)
  ++ story 5200 "Non0r3c16" (know [isNetwork] ++ on nwOverNon3gpp [] [atucNon3gpp] ++ ends)
  ++ story 5300 "Non0r3c17" (know [isNetwork] ++ on nwOverNon3gpp [] [rateControlNon3gpp] ++ ends)
  ++ story 5400 "Non0r3c18" (know [isNetwork] ++ on nwOverNon3gpp [] [cause82Non3gpp] ++ ends)
  ++ story 5500 "Non0r3c19" (know [isNetwork] ++ on nwOverNon3gpp [] [mbsNon3gpp] ++ ends)
  ++ story 5600 "Non0r3c20" (know [isNetwork] ++ on nwOverNon3gpp [] [redundantNon3gpp] ++ ends)
  ++ story 5700 "Non0r4c0" (know [isUe] ++ on ueEmergencyTrigger [abortsNon3gppProcedure] ++ ends)
  ++ story 5800 "Non0r5c0" (know [isUe] ++ on ueOpensN1Non3gpp [determinesIdentitiesNon3gpp] ++ ends)
  ++ story 5900 "Non0r5c1" (know [isUe, identity1] ++ on ueOpensN1Non3gpp [causeMps] ++ ends)
  ++ story 6000 "Non0r5c2" (know [isUe, identity2] ++ lack [identity1] ++ on ueOpensN1Non3gpp [causeMcs] ++ ends)
  ++ story 6100 "Non0r5c3" (know [isUe, identity11or15] ++ lack [identity1, identity2] ++ on ueOpensN1Non3gpp [causeHighPriority] ++ ends)
  ++ story 6200 "Non0r5c4" (know [isUe, identity12to14] ++ lack [identity1, identity2, identity11or15] ++ on ueOpensN1Non3gpp [causeHighPriority] ++ ends)
  ++ story 6300 "Non0r5c5" (know [isUe, attemptEmergency] ++ lack [identity1, identity2, identity11or15, identity12to14] ++ on ueOpensN1Non3gpp [causeEmergency] ++ ends)
  ++ story 6400 "Non0r5c6" (know [isUe, attemptMoSignalling] ++ lack [attemptEmergency, identity1, identity2, identity11or15, identity12to14] ++ on ueOpensN1Non3gpp [causeMoSignalling] ++ ends)
  ++ story 6500 "Non0r5c7" (know [isUe, attemptMoData] ++ lack [attemptEmergency, attemptMoSignalling, identity1, identity2, identity11or15, identity12to14] ++ on ueOpensN1Non3gpp [causeMoData] ++ ends)
  ++ story 6600 "Non0r5c8" (know [isUe, attemptMoSms] ++ lack [attemptEmergency, attemptMoSignalling, attemptMoData, identity1, identity2, identity11or15, identity12to14] ++ on ueOpensN1Non3gpp [causeMoSms] ++ ends)
  ++ story 6700 "Non0r5c9" (know [isUe, attemptVoice] ++ lack [attemptEmergency, attemptMoSignalling, attemptMoData, attemptMoSms, identity1, identity2, identity11or15, identity12to14] ++ on ueOpensN1Non3gpp [causeVoice] ++ ends)
  ++ story 6800 "Non0r5c10" (know [isUe, attemptVideo] ++ lack [attemptEmergency, attemptMoSignalling, attemptMoData, attemptMoSms, attemptVoice, identity1, identity2, identity11or15, identity12to14] ++ on ueOpensN1Non3gpp [causeVideo] ++ ends)
  ++ story 6900 "Non0r6c0" (know [isUe, voiceOngoing] ++ on ueStartsIdleProcedure [mapsToVoice] ++ ends)
  ++ story 7000 "Non0r6c1" (know [isUe, videoOngoing] ++ lack [voiceOngoing] ++ on ueStartsIdleProcedure [mapsToVideo] ++ ends)
  ++ story 7100 "Non0r6c2" (know [isUe, smsIpOngoing] ++ lack [videoOngoing, voiceOngoing] ++ on ueStartsIdleProcedure [mapsToSmsIp] ++ ends)
  ++ story 7200 "Non0r7c0" (know [isUe, noUsimInMe] ++ on ueLosesNon3gppService [entersLimitedNon3gpp] ++ ends)
  ++ story 7300 "Non0r7c1" (know [isUe, illegalUeNon3gpp] ++ on ueLosesNon3gppService [entersLimitedNon3gpp] ++ ends)
  ++ story 7400 "Non0r7c2" (know [isUe, rejectedNon3gppCause] ++ on ueLosesNon3gppService [entersLimitedNon3gpp] ++ ends)

def genNonThreeGpp0Subject : Subject where
  title := "NAS over non-3GPP access, part 1"
  members := [⟨non3gppConnection.watch⟩, ⟨mayNameSessionsNon3gpp.watch⟩, ⟨notOverNon3gppUe.watch⟩, ⟨notOverNon3gppNw.watch⟩, ⟨emergencyLeavesNon3gpp.watch⟩, ⟨establishmentCauseNon3gpp.watch⟩, ⟨idleAttemptByCall.watch⟩, ⟨limitedServiceNon3gpp.watch⟩]
  scenario := genNonThreeGpp0Scenario
  together := Or.inr (by decide +kernel)

def genNonThreeGpp1Scenario : List Event :=
  story 1000 "Non1r0c0" (know [isUe, validUsim] ++ on ueInLimitedNon3gpp [selectsNetworkAs24502] ++ ends)
  ++ story 1100 "Non1r0c1" (know [isUe, wantsEmergencyRegistration] ++ on ueInLimitedNon3gpp [takesN3iwfPlmn] ++ ends)
  ++ story 1200 "Non1r1c0" (know [isUe] ++ lack [validUsim, wantsEmergencyRegistration] ++ on ueInLimitedNon3gpp [] [registersWithoutUsim] ++ ends)
  ++ story 1300 "Non1r2c0" (know [isNetwork] ++ on twifServesN5cw [twifRegisters] ++ ends)
  ++ story 1400 "Non1r2c1" (know [isNetwork, ipLost, sessionHeld] ++ on twifServesN5cw [twifReleases] ++ ends)
  ++ story 1500 "Non1r3c0" (know [isNetwork, ipConfigRequested] ++ on twifServesN5cw [twifAsksSession] ++ ends)
  ++ story 1600 "Non1r4c0" (know [isNetwork, sessionHeld] ++ on twifServesN5cw [] [twifSecondSession] ++ ends)

def genNonThreeGpp1Subject : Subject where
  title := "NAS over non-3GPP access, part 2"
  members := [⟨inLimitedNon3gpp.watch⟩, ⟨noRegistrationWithoutUsim.watch⟩, ⟨twifActs.watch⟩, ⟨twifMayAskSession.watch⟩, ⟨twifOneSession.watch⟩]
  scenario := genNonThreeGpp1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
