import FiveG.Nas.Mobility.Unprotected
import FiveG.Nas.Story

/-! The subjects of requirements for a UE receiving reject messages without integrity protection (24.501 5.3.20). -/
namespace FiveG.Nas

def mmUnprotected0Scenario : List Event :=
  story 1000 "U0r0c0u" (know [isUe] ++ lack [usesT3245, snpnMode] ++ on counterMoment [keepsPlmnCounters, keepsCountersStored] ++ ends)
  ++ story 1100 "U0r0c2u" (know [isUe, supportsMint] ++ lack [usesT3245, snpnMode] ++ on counterMoment [keepsDisasterCounters] ++ ends)
  ++ story 1200 "U0r0c3u" (know [isUe, supportsNonEps] ++ lack [usesT3245] ++ on counterMoment [keepsNonGprsCounter] ++ ends)
  ++ story 1300 "U0r1c0u" (know [isUe, snpnMode] ++ lack [usesT3245] ++ on counterMoment [keepsSnpnCounters, keepsCountersStored] ++ ends)
  ++ story 1400 "U0r1c1u" (know [isUe, snpnMode, supportsSnpnOverNon3gpp] ++ lack [usesT3245] ++ on counterMoment [keepsSnpnNon3gppCounters] ++ ends)
  ++ story 1500 "U0r2c0u" (know [isUe] ++ lack [usesT3245] ++ on countersErased [erasesCounters] ++ ends)
  ++ story 1600 "U0r3c0u" (know [isUe] ++ lack [usesT3245] ++ on micoOrPsmToggled [] [changesCounters] ++ ends)
  ++ story 1700 "U0r4c0u" (know [isUe, notProtected, plmnListedCause, runs t3510] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [stops t3510] ++ ends)
  ++ story 1800 "U0r4c1u" (know [isUe, notProtected, plmnListedCause, runs t3517] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [stops t3517] ++ ends)
  ++ story 1900 "U0r4c2u" (know [isUe, notProtected, plmnListedCause] ++ lack [usesT3245, snpnMode, runs t3247] ++ on getsUnprotectedReject [startsT3247Plmn] ++ ends)
  ++ story 2000 "U0r5c0u" (know [isUe, notProtected, snpnMode, snpnListedCause, runs t3510] ++ lack [usesT3245] ++ on getsUnprotectedReject [stops t3510] ++ ends)
  ++ story 2100 "U0r5c2u" (know [isUe, notProtected, snpnMode, snpnListedCause, localizedWithPeriod] ++ lack [usesT3245, runs t3247] ++ on getsUnprotectedReject [startsT3247InPeriod] ++ ends)
  ++ story 2200 "U0r5c4u" (know [isUe, notProtected, snpnMode, snpnListedCause] ++ lack [usesT3245, runs t3247, localizedWithPeriod, cause3674] ++ on getsUnprotectedReject [startsT3247Plmn] ++ ends)
  ++ story 2300 "U0r6c0u" (know [isUe, notProtected, cause367, via3gpp, registeredOtherAccess] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [storesTaiForRoaming, enters limitedService, searchesOtherTa] ++ ends)
  ++ story 2400 "U0r6c2u" (know [isUe, notProtected, snpnMode, cause367, via3gpp, registeredOtherAccess] ++ lack [usesT3245, onboardingNow] ++ on getsUnprotectedReject [storesTaiForRoaming, enters limitedService, searchesOtherTa] ++ ends)
  ++ story 2500 "U0r6c3u" (know [isUe, notProtected, snpnMode, cause367, registeredOtherAccess] ++ lack [usesT3245, via3gpp, onboardingNow] ++ on getsUnprotectedReject [enters limitedService] ++ ends)
  ++ story 2600 "U0r7c0u" (know [isUe, notProtected, cause367, registeredOtherAccess, otherAccessPointAvailable] ++ lack [usesT3245, snpnMode, via3gpp] ++ on getsUnprotectedReject [attemptsOtherAccessPoint] ++ ends)

def mmUnprotected0Subject : Subject where
  title := "5GMM: reject messages without integrity protection, part 1"
  members := [⟨maintainsPlmnCounters.watch⟩, ⟨maintainsSnpnEntryCounters.watch⟩, ⟨erasesCountersWhenUiccRemoved.watch⟩, ⟨countersSurviveMico.watch⟩, ⟨unprotectedStopsTimersPlmn.watch⟩, ⟨unprotectedStopsTimersSnpn.watch⟩, ⟨unprotectedForbidsTaOtherAccess.watch⟩, ⟨mayTryOtherAccessPointNon3gpp.watch⟩]
  scenario := mmUnprotected0Scenario
  together := Or.inr (by decide +kernel)

def mmUnprotected1Scenario : List Event :=
  story 1000 "U1r0c0u" (know [isUe, notProtected, cause367, via3gpp, gprsInvalidBelow] ++ lack [usesT3245, snpnMode, registeredOtherAccess] ++ on getsUnprotectedReject [setsUpdateStatus roamingNotAllowed, storesStatusAs51322, dropsAccessIdentities, increments usimCounter, storesTaiForRoaming, enters limitedService, searchesOtherTa] ++ ends)
  ++ story 1100 "U1r0c5u" (know [isUe, notProtected, cause367, via3gpp, gprsInvalidBelow, byService] ++ lack [usesT3245, snpnMode, registeredOtherAccess] ++ on getsUnprotectedReject [resets serviceCounter] ++ ends)
  ++ story 1200 "U1r0c9u" (know [isUe, notProtected, cause367, via3gpp, gprsInvalidBelow, singleRegistration] ++ lack [usesT3245, snpnMode, registeredOtherAccess] ++ on getsUnprotectedReject [handlesEmmAs24301] ++ ends)
  ++ story 1300 "U1r1c0u" (know [isUe, notProtected, cause367, non3gppInvalidBelow] ++ lack [usesT3245, snpnMode, via3gpp, registeredOtherAccess] ++ on getsUnprotectedReject [setsUpdateStatus roamingNotAllowed, storesStatusAs51322, dropsAccessIdentities, enters limitedService, increments non3gppInvalidCounter] ++ ends)
  ++ story 1400 "U1r1c1u" (know [isUe, notProtected, snpnMode, cause367, entryInvalidNon3gppBelow] ++ lack [usesT3245, via3gpp, registeredOtherAccess, onboardingNow] ++ on getsUnprotectedReject [setsUpdateStatus roamingNotAllowed, storesStatusAs51322, dropsAccessIdentities, enters limitedService, increments entryNon3gppCounter] ++ ends)
  ++ story 1500 "U1r2c0u" (know [isUe, notProtected, cause367, via3gpp, gprsInvalidBelow, otherAccessUsable] ++ lack [usesT3245, snpnMode, registeredOtherAccess] ++ on getsUnprotectedReject [attemptsOverNon3gpp] ++ ends)
  ++ story 1600 "U1r2c2u" (know [isUe, notProtected, snpnMode, cause367, via3gpp, entryInvalid3gppBelow, otherAccessUsable] ++ lack [usesT3245, registeredOtherAccess, onboardingNow] ++ on getsUnprotectedReject [attemptsOverNon3gpp] ++ ends)
  ++ story 1700 "U1r2c3u" (know [isUe, notProtected, snpnMode, cause367, entryInvalidNon3gppBelow, otherAccessUsable] ++ lack [usesT3245, via3gpp, registeredOtherAccess, onboardingNow] ++ on getsUnprotectedReject [attemptsOver3gpp] ++ ends)
  ++ story 1800 "U1r3c0u" (know [isUe, notProtected, cause367, via3gpp] ++ lack [usesT3245, snpnMode, registeredOtherAccess, gprsInvalidBelow] ++ on getsUnprotectedReject [proceedsAs551And561] ++ ends)
  ++ story 1900 "U1r3c2u" (know [isUe, notProtected, snpnMode, cause367, via3gpp] ++ lack [usesT3245, registeredOtherAccess, entryInvalid3gppBelow, onboardingNow] ++ on getsUnprotectedReject [proceedsAs551And561] ++ ends)
  ++ story 2000 "U1r3c3u" (know [isUe, notProtected, snpnMode, cause367] ++ lack [usesT3245, via3gpp, registeredOtherAccess, entryInvalidNon3gppBelow, onboardingNow] ++ on getsUnprotectedReject [proceedsAs551And561] ++ ends)
  ++ story 2100 "U1r4c0u" (know [isUe, notProtected, cause121315] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [proceedsAs551And561] ++ ends)
  ++ story 2200 "U1r4c5u" (know [isUe, notProtected, snpnMode, cause72Only] ++ lack [usesT3245] ++ on getsUnprotectedReject [proceedsAs551And561] ++ ends)
  ++ story 2300 "U1r4c9u" (know [isUe, notProtected, snpnMode, cause367, onboardingNow] ++ lack [usesT3245] ++ on getsUnprotectedReject [proceedsAs551And561] ++ ends)
  ++ story 2400 "U1r5c0u" (know [isUe, notProtected, cause121315, via3gpp, otherAccessUsable] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [attemptsOverNon3gpp] ++ ends)
  ++ story 2500 "U1r5c1u" (know [isUe, notProtected, snpnMode, cause121315, otherAccessUsable] ++ lack [usesT3245, via3gpp] ++ on getsUnprotectedReject [attemptsOver3gpp] ++ ends)
  ++ story 2600 "U1r6c0u" (know [isUe, notProtected, cause113673, inHomePlmn] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [setsUpdateStatus roamingNotAllowed, storesStatusAs51322, dropsAccessIdentities, enters limitedService] ++ ends)
  ++ story 2700 "U1r6c3u" (know [isUe, notProtected, cause113673, inHomePlmn, via3gpp] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [deletes equivalentPlmns, storesTaiForRoaming, searchesOtherTa] ++ ends)
  ++ story 2800 "U1r6c5u" (know [isUe, notProtected, cause73Only, inHomePlmn, via3gpp, singleRegistration] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [eps73] ++ ends)
  ++ story 2900 "U1r7c0u" (know [isUe, notProtected, cause113673, inHomePlmn, via3gpp, otherAccessUsable] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [attemptsOverNon3gpp] ++ ends)

def mmUnprotected1Subject : Subject where
  title := "5GMM: reject messages without integrity protection, part 2"
  members := [⟨unprotectedInvalidates3gpp.watch⟩, ⟨unprotectedInvalidatesNon3gpp.watch⟩, ⟨mayTryOtherAccessAfterInvalid.watch⟩, ⟨unprotectedOtherwiseAs551.watch⟩, ⟨unprotectedAs551ForOthers.watch⟩, ⟨mayTryOtherAccessForArea.watch⟩, ⟨unprotectedInHome.watch⟩, ⟨mayTryOtherAccessInHome.watch⟩]
  scenario := mmUnprotected1Scenario
  together := Or.inr (by decide +kernel)

def mmUnprotected2Scenario : List Event :=
  story 1000 "U2r0c0u" (know [isUe, notProtected, cause113673, plmnCounterBelow] ++ lack [usesT3245, snpnMode, inHomePlmn] ++ on getsUnprotectedReject [increments accessPlmnCounter] ++ ends)
  ++ story 1100 "U2r0c1u" (know [isUe, notProtected, snpnMode, cause367475, snpnCounterBelow] ++ lack [usesT3245] ++ on getsUnprotectedReject [increments accessSnpnCounter] ++ ends)
  ++ story 1200 "U2r0c2u" (know [isUe, notProtected, snpnMode, cause367, onboardingNow, snpnCounterBelow] ++ lack [usesT3245] ++ on getsUnprotectedReject [increments accessSnpnCounter] ++ ends)
  ++ story 1300 "U2r1c0u" (know [isUe, notProtected, cause27Only, n1CounterBelow] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [increments accessN1Counter] ++ ends)
  ++ story 1400 "U2r1c2u" (know [isUe, notProtected, snpnMode, cause27Only, snpnCounterBelow] ++ lack [usesT3245] ++ on getsUnprotectedReject [increments accessSnpnCounter] ++ ends)
  ++ story 1500 "U2r1c3u" (know [isUe, notProtected, snpnMode, cause72Only, snpnNon3gppCounterBelow] ++ lack [usesT3245] ++ on getsUnprotectedReject [increments snpnNon3gppCounter] ++ ends)
  ++ story 1600 "U2r2c0u" (know [isUe, notProtected, cause31Only, supportsCiotOptimizations] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [dropsUnprotectedReject] ++ ends)
  ++ story 1700 "U2r2c1u" (know [isUe, notProtected, cause62Only] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [dropsUnprotectedReject] ++ ends)
  ++ story 1800 "U2r3c0u" (know [isUe, notProtected, cause31Only, supportsCiotOptimizations] ++ lack [usesT3245, snpnMode, discardingIt] ++ on getsUnprotectedReject [setsUpdateStatus roamingNotAllowed, storesTaiForRoaming, searchesOtherTa] ++ ends)
  ++ story 1900 "U2r3c1u" (know [isUe, notProtected, cause62Only] ++ lack [usesT3245, snpnMode, discardingIt] ++ on getsUnprotectedReject [setsUpdateStatus roamingNotAllowed, storesTaiForRoaming, searchesOtherTa] ++ ends)
  ++ story 2000 "U2r4c0u" (know [isUe, notProtected, cause31Only, supportsCiotOptimizations, statusSetRoamingNotAllowed] ++ lack [usesT3245, snpnMode, discardingIt] ++ on getsUnprotectedReject [storesStatusAs51322] ++ ends)
  ++ story 2100 "U2r4c1u" (know [isUe, notProtected, cause62Only, statusSetRoamingNotAllowed] ++ lack [usesT3245, snpnMode, discardingIt] ++ on getsUnprotectedReject [storesStatusAs51322] ++ ends)
  ++ story 2200 "U2r5c0u" (know [isUe, notProtected, cause80Only, disasterCounterBelow] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [increments disasterCounter] ++ ends)
  ++ story 2300 "U2r6c0u" (know [isUe] ++ lack [usesT3245, snpnMode] ++ on (expires t3247) [removesUnprotectedTas, clearsNon3gppForbidden, reenablesN1Plmns, registersOrSelects, disasterAvailableAgain, clearsExtensionButDisasterPlmn] ++ ends)
  ++ story 2400 "U2r6c3u" (know [isUe, nonGprsInvalidBelow] ++ lack [usesT3245, snpnMode] ++ on (expires t3247) [validatesNonEps] ++ ends)
  ++ story 2500 "U2r6c6u" (know [isUe, supportsS1] ++ lack [usesT3245, snpnMode] ++ on (expires t3247) [t3247As24301] ++ ends)
  ++ story 2600 "U2r7c0u" (know [isUe, snpnMode] ++ lack [usesT3245] ++ on (expires t3247) [removesUnprotectedTas, validatesEntries, clearsForbiddenSnpns, reenablesN1Snpns, registersOrSelects] ++ ends)

def mmUnprotected2Subject : Subject where
  title := "5GMM: reject messages without integrity protection, part 3"
  members := [⟨countsRejectsAway.watch⟩, ⟨countsN1Rejects.watch⟩, ⟨mayDiscardCause31Or62.watch⟩, ⟨shouldForbidForCause31Or62.watch⟩, ⟨storesStatusForCause31Or62.watch⟩, ⟨countsDisasterRejects.watch⟩, ⟨t3247ExpiryPlmn.watch⟩, ⟨t3247ExpirySnpn.watch⟩]
  scenario := mmUnprotected2Scenario
  together := Or.inr (by decide +kernel)

def mmUnprotected3Scenario : List Event :=
  story 1000 "U3r0c0u" (know [isUe] ++ lack [usesT3245, snpnMode, uiccRemovedNow] ++ on switchOffOrUicc [clearsForbiddenPlmns] ++ ends)
  ++ story 1100 "U3r0c1u" (know [isUe, snpnMode] ++ lack [usesT3245] ++ on switchOffOrUicc [clearsForbiddenSnpns] ++ ends)
  ++ story 1200 "U3r1c0u" (know [isUe, uiccRemovedNow] ++ lack [usesT3245, snpnMode] ++ on switchOffOrUicc [clearsForbiddenPlmns] ++ ends)
  ++ story 1300 "U3r2c0u" (know [isUe] ++ lack [usesT3245] ++ on plmnLeavesForbidden [resets accessPlmnCounter] ++ ends)
  ++ story 1400 "U3r3c0u" (know [isUe, snpnMode] ++ lack [usesT3245] ++ on entryUpdatedSnpn [clearsEntrySnpns] ++ ends)

def mmUnprotected3Subject : Subject where
  title := "5GMM: reject messages without integrity protection, part 4"
  members := [⟨clearsForbiddenAtSwitchOff.watch⟩, ⟨shouldClearForbiddenOnUsimRemoval.watch⟩, ⟨resetsCounterWhenPlmnAllowed.watch⟩, ⟨clearsSnpnsOnEntryUpdate.watch⟩]
  scenario := mmUnprotected3Scenario
  together := Or.inr (by decide +kernel)

def mmUnprotected4Scenario : List Event :=
  story 1000 "U4r0c0u" (know [isUe, notProtected, plmnListedCause, runs t3247] ++ lack [usesT3245, snpnMode] ++ on getsUnprotectedReject [stops t3510] [startsT3247Plmn] ++ ends)
  ++ story 1100 "U4r0c1u" (know [isUe, notProtected, snpnMode, snpnListedCause, runs t3247] ++ lack [usesT3245] ++ on getsUnprotectedReject [stops t3510] [startsT3247Short] ++ ends)
  ++ story 1200 "U4r1c0u" (know [isUe, notProtected, cause367, via3gpp] ++ lack [usesT3245, snpnMode, registeredOtherAccess, gprsInvalidBelow] ++ on getsUnprotectedReject [proceedsAs551And561] [increments usimCounter] ++ ends)
  ++ story 1300 "U4r1c1u" (know [isUe, notProtected, snpnMode, cause367475] ++ lack [usesT3245, snpnCounterBelow] ++ on getsUnprotectedReject [proceedsAs551And561] [increments accessSnpnCounter] ++ ends)

def mmUnprotected4Subject : Subject where
  title := "5GMM: reject messages without integrity protection, part 5"
  members := [⟨t3247KeptRunning.watch⟩, ⟨countersStopAtMaximum.watch⟩]
  scenario := mmUnprotected4Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
