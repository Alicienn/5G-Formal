import FiveG.Nas.General.Satellite
import FiveG.Nas.Story

/-! The subjects of nAS over non-terrestrial networks and minimization of service interruption (24.501 4.23, 4.24) -/
namespace FiveG.Nas

def genSatellite0Scenario : List Event :=
  story 1000 "Sat0r0c0" (know [isUe, sameEntryThere] ++ on ueStoresLocationEntry [deletesSameEntry] ++ ends)
  ++ story 1100 "Sat0r0c1" (know [isUe, locationListFull] ++ on ueStoresLocationEntry [dropsOldestLocationEntry] ++ ends)
  ++ story 1200 "Sat0r0c2" (know [isUe] ++ on ueStoresLocationEntry [storesLocationEntry] ++ ends)
  ++ story 1300 "Sat0r0c3" (know [isUe, lowerBoundGiven] ++ on ueStoresLocationEntry [startsEntryTimerBounded] ++ ends)
  ++ story 1400 "Sat0r0c4" (know [isUe] ++ lack [lowerBoundGiven] ++ on ueStoresLocationEntry [startsEntryTimerFree] ++ ends)
  ++ story 1500 "Sat0r1c0" (know [isUe] ++ lack [farFromEntry, forEmergencyAccess] ++ on ueAccessesListedPlmn [] [attemptsListedPlmn] ++ ends)
  ++ story 1600 "Sat0r2c0" (know [isUe, registeredToEntryPlmn] ++ on ueEntryEnds [removesLocationEntry] ++ ends)
  ++ story 1700 "Sat0r2c1" (know [isUe, entryTimerExpired] ++ on ueEntryEnds [removesLocationEntry] ++ ends)
  ++ story 1800 "Sat0r2c2" (know [isUe, limitedDeregistered] ++ on ueEntryEnds [selectsPlmnAfterEntry] ++ ends)
  ++ story 1900 "Sat0r3c0" (know [isUe, farFromEntry] ++ on ueEntryEnds [removesLocationEntry] ++ ends)
  ++ story 2000 "Sat0r4c0" (know [isUe, switchedOff] ++ on ueLocationListsLifecycle [keepsLocationLists] ++ ends)
  ++ story 2100 "Sat0r4c1" (know [isUe, usimTakenOut] ++ on ueLocationListsLifecycle [deletesLocationLists] ++ ends)
  ++ story 2200 "Sat0r4c2" (know [isUe, timerRanAtOff, offTimeKnown, remainderLeft] ++ on ueLocationListsLifecycle [restartsWithRemainder] ++ ends)
  ++ story 2300 "Sat0r4c3" (know [isUe, timerRanAtOff] ++ lack [offTimeKnown] ++ on ueLocationListsLifecycle [restartsWithRemaining] ++ ends)
  ++ story 2400 "Sat0r5c0" (know [isUe, timerOfUeMm] ++ on satelliteTimerStarts [satTimerUeMm] ++ ends)
  ++ story 2500 "Sat0r5c1" (know [isUe, timerOfUeSm] ++ on satelliteTimerStarts [satTimerUeSm] ++ ends)
  ++ story 2600 "Sat0r6c0" (know [isNetwork, timerOfAmf] ++ on satelliteTimerStarts [satTimerAmf] ++ ends)
  ++ story 2700 "Sat0r6c1" (know [isNetwork, smfExtended] ++ on satelliteTimerStarts [satTimerSmf] ++ ends)
  ++ story 2800 "Sat0r7c0" (know [isUe, satelliteAccess] ++ on nasTimerRuns [] [recomputesTimer] ++ ends)

def genSatellite0Subject : Subject where
  title := "NAS over non-terrestrial networks and minimization of service interruption, part 1"
  members := [⟨storesLocationEntryRule.watch⟩, ⟨listedPlmnOnlyIf.watch⟩, ⟨endsLocationEntry.watch⟩, ⟨mayDropFarEntry.watch⟩, ⟨locationListsLifecycle.watch⟩, ⟨satelliteTimers.watch⟩, ⟨satelliteTimersNw.watch⟩, ⟨satelliteTimerFixed.watch⟩]
  scenario := genSatellite0Scenario
  together := Or.inr (by decide +kernel)

def genSatellite1Scenario : List Event :=
  story 1000 "Sat1r0c0" (know [isNetwork] ++ on amfLearnsSatellite [storesSatelliteAccess] ++ ends)
  ++ story 1100 "Sat1r1c0" (know [isUe] ++ on ueGetsSeveralTacs [buildsTais] ++ ends)
  ++ story 1200 "Sat1r1c1" (know [isUe, someInArea, someAllowedInArea] ++ on ueGetsSeveralTacs [picksAllowedInArea] ++ ends)
  ++ story 1300 "Sat1r1c2" (know [isUe, someInArea] ++ lack [someAllowedInArea] ++ on ueGetsSeveralTacs [picksInArea] ++ ends)
  ++ story 1400 "Sat1r1c3" (know [isUe, someNotForbidden] ++ lack [someInArea] ++ on ueGetsSeveralTacs [picksNotForbidden] ++ ends)
  ++ story 1500 "Sat1r1c4" (know [isUe] ++ lack [someInArea, someNotForbidden] ++ on ueGetsSeveralTacs [picksAnyTai] ++ ends)
  ++ story 1600 "Sat1r2c0" (know [isUe] ++ on ueMintStores [storesMintInfo] ++ ends)
  ++ story 1700 "Sat1r3c0" (know [isUe] ++ on ueMintDeregisters [] [deletesMintInfo] ++ ends)
  ++ story 1800 "Sat1r4c0" (know [isUe] ++ lack [hasRoamingWaitRange] ++ on ueSelectsDisasterPlmn [registersForDisaster] ++ ends)
  ++ story 1900 "Sat1r4c1" (know [isUe, priorityIdentityValid] ++ on ueSelectsDisasterPlmn [registersForDisaster] ++ ends)
  ++ story 2000 "Sat1r4c2" (know [isUe, hasRoamingWaitRange] ++ lack [priorityIdentityValid] ++ on ueSelectsDisasterPlmn [startsRoamingWait] ++ ends)
  ++ story 2100 "Sat1r5c0" (know [isUe] ++ lack [needsEmergencySession] ++ on ueDisasterWaitRuns [] [registersDuringWait] ++ ends)
  ++ story 2200 "Sat1r6c0" (know [isUe, needsEmergencySession] ++ on ueDisasterWaitRuns [emergencyRegistersKeepingTimer] ++ ends)
  ++ story 2300 "Sat1r7c0" (know [isUe] ++ lack [emergencySessionNow] ++ on ueDisasterWaitExpires [registersAtWaitEnd] ++ ends)
  ++ story 2400 "Sat1r7c1" (know [isUe, emergencySessionNow] ++ on ueDisasterWaitExpires [registersAfterEmergencyEnds] ++ ends)

def genSatellite1Subject : Subject where
  title := "NAS over non-terrestrial networks and minimization of service interruption, part 2"
  members := [⟨storesSatelliteIndication.watch⟩, ⟨selectsTaiOfTacs.watch⟩, ⟨storesMint.watch⟩, ⟨keepsMintDeregistered.watch⟩, ⟨disasterRegistration.watch⟩, ⟨quietDuringDisasterWait.watch⟩, ⟨emergencyDuringWait.watch⟩, ⟨afterDisasterWait.watch⟩]
  scenario := genSatellite1Scenario
  together := Or.inr (by decide +kernel)

def genSatellite2Scenario : List Event :=
  story 1000 "Sat2r0c0" (know [isUe] ++ on ueDisasterWaitExpires [] [restartsWaitTimer] ++ ends)
  ++ story 1100 "Sat2r1c0" (know [isUe, disasterRoamingWaitRuns] ++ on ueDisasterEnds [stopsRoamingWait] ++ ends)
  ++ story 1200 "Sat2r1c1" (know [isUe] ++ lack [alreadyAllowable] ++ on ueDisasterEnds [selectsPlmnAfterEntry] ++ ends)
  ++ story 1300 "Sat2r1c2" (know [isUe, backToDisasterPlmn] ++ lack [returnIdentityValid] ++ on ueDisasterEnds [startsReturnWait] ++ ends)
  ++ story 1400 "Sat2r1c3" (know [isUe] ++ lack [backToDisasterPlmn] ++ on ueDisasterEnds [registersOnReturn] ++ ends)
  ++ story 1500 "Sat2r1c4" (know [isUe, returnIdentityValid] ++ on ueDisasterEnds [registersOnReturn] ++ ends)
  ++ story 1600 "Sat2r2c0" (know [isNetwork] ++ lack [amfOfAllowable] ++ on amfDisasterArea [onlyDisasterTais] ++ ends)
  ++ story 1700 "Sat2r2c1" (know [isNetwork, amfOfAllowable] ++ on amfDisasterArea [onlyRestrictedDisasterTais] ++ ends)
  ++ story 1800 "Sat2r3c0" (know [isNetwork] ++ on amfDisasterOver [commandsEmergencyRegisteredMint] ++ ends)
  ++ story 1900 "Sat2r4c0" (know [isUe] ++ lack [needsEmergencyOrFallback] ++ on ueDisasterRoams [saysS1Unsupported] ++ ends)
  ++ story 2000 "Sat2r4c1" (know [isUe, registeredForDisasterRoaming, needsEmergencyOrFallback] ++ on ueDisasterRoams [updatesSayingS1] ++ ends)
  ++ story 2100 "Sat2r4c2" (know [isUe, registeredForDisasterRoaming, rplmnNoLongerForbidden] ++ on ueDisasterRoams [deregistersAndSelects] ++ ends)
  ++ story 2200 "Sat2r5c0" (know [isUe, registeredForDisasterRoaming] ++ lack [needsEmergencyOrFallback] ++ on ueDisasterRoams [] [mintToEps] ++ ends)

def genSatellite2Subject : Subject where
  title := "NAS over non-terrestrial networks and minimization of service interruption, part 3"
  members := [⟨noWaitAgain.watch⟩, ⟨whenDisasterEnds.watch⟩, ⟨disasterAreaTais.watch⟩, ⟨emergencyAfterDisaster.watch⟩, ⟨disasterRoamingS1.watch⟩, ⟨noEpsForDisasterRoaming.watch⟩]
  scenario := genSatellite2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
