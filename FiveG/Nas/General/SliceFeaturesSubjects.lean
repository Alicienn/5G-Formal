import FiveG.Nas.General.SliceFeatures
import FiveG.Nas.Story

/-! The subjects of network slice replacement, time validity, usage control, NS-AoS and partial slices (24.501 4.6.2.7 to 4.6.2.11) -/
namespace FiveG.Nas

def genSliceFeatures0Scenario : List Event :=
  story 1000 "Sli0r0c0" (know [isNetwork, bothSupportReplacement, altMissingAllowed] ++ on nwReplacesSlice [givesAltInAllowed] ++ ends)
  ++ story 1100 "Sli0r0c1" (know [isNetwork, bothSupportReplacement, altMissingConfigured] ++ on nwReplacesSlice [givesAltInConfigured] ++ ends)
  ++ story 1200 "Sli0r0c2" (know [isNetwork, bothSupportReplacement, altMissingNsag] ++ on nwReplacesSlice [givesAltInNsag] ++ ends)
  ++ story 1300 "Sli0r0c3" (know [isNetwork, bothSupportReplacement] ++ lack [mappedGivenAtAll] ++ on nwReplacesSlice [givesAltMapping] ++ ends)
  ++ story 1400 "Sli0r0c4" (know [isNetwork, bothSupportReplacement, mappedGivenAtAll, replacedIsVisited] ++ on nwReplacesSlice [givesAltMapping] ++ ends)
  ++ story 1500 "Sli0r0c5" (know [isNetwork, bothSupportReplacement, mappedGivenAtAll, replacedIsHome] ++ on nwReplacesSlice [givesAltMapping] ++ ends)
  ++ story 1600 "Sli0r1c0" (know [isNetwork, altNeedsNssaa] ++ on nwReplacesSlice [altFromSubscription] ++ ends)
  ++ story 1700 "Sli0r1c1" (know [isNetwork, altNeedsNssaa] ++ lack [altNssaaDone] ++ on nwReplacesSlice [nssaaForAlt] ++ ends)
  ++ story 1800 "Sli0r2c0" (know [isNetwork, altNeedsNssaa] ++ lack [altNssaaDone] ++ on nwReplacesSlice [] [replacesBeforeNssaa] ++ ends)
  ++ story 1900 "Sli0r2c1" (know [isNetwork, reNssaaOnReplaced] ++ on nwReplacesSlice [] [replacesBeforeReNssaa] ++ ends)
  ++ story 2000 "Sli0r3c0" (know [isNetwork, reNssaaOnReplaced] ++ on nwReplacesSlice [continuesReNssaa] ++ ends)
  ++ story 2100 "Sli0r4c0" (know [isNetwork] ++ on nwGetsAltRequested [checksAltAgainstStored] ++ ends)
  ++ story 2200 "Sli0r5c0" (know [isNetwork, someReplacedBack] ++ lack [allReplacedBack] ++ on nwReplacedBack [givesAltWithoutPair] ++ ends)
  ++ story 2300 "Sli0r5c1" (know [isNetwork, allReplacedBack] ++ on nwReplacedBack [givesEmptyAlt] ++ ends)
  ++ story 2400 "Sli0r5c2" (know [isNetwork, altGoneReplacedNot] ++ on nwReplacedBack [givesAltWithoutPair] ++ ends)
  ++ story 2500 "Sli0r5c3" (know [isNetwork, someReplacedBack, altNotSubscribed] ++ on nwReplacedBack [givesAllowedWithoutAlt] ++ ends)
  ++ story 2600 "Sli0r5c4" (know [isNetwork, someReplacedBack, altNotSubscribed, altNotOnOtherAccess] ++ on nwReplacedBack [givesConfiguredWithoutAlt] ++ ends)
  ++ story 2700 "Sli0r6c0" (know [isNetwork, altNotSubscribed] ++ on nwReplacedRemoved [givesAllowedWithoutAlt] ++ ends)
  ++ story 2800 "Sli0r7c0" (know [isNetwork, altNotSubscribed, altNotOnOtherAccess] ++ on nwReplacedRemoved [givesConfiguredWithoutAlt] ++ ends)

def genSliceFeatures0Subject : Subject where
  title := "Network slice replacement, time validity, usage control, NS-AoS and partial slices, part 1"
  members := [⟨replacesSliceAsListed.watch⟩, ⟨altNssaaFirst.watch⟩, ⟨noReplacementBeforeNssaa.watch⟩, ⟨keepsReNssaa.watch⟩, ⟨verifiesAltRequested.watch⟩, ⟨updatesAltWhenBack.watch⟩, ⟨dropsAltOnRemoval.watch⟩, ⟨mayDropAltFromConfigured.watch⟩]
  scenario := genSliceFeatures0Scenario
  together := Or.inr (by decide +kernel)

def genSliceFeatures1Scenario : List Event :=
  story 1000 "Sli1r0c0" (know [isNetwork] ++ on nwUeLeavesReplacedAos [givesAllowedWithoutReplaced] ++ ends)
  ++ story 1100 "Sli1r1c0" (know [isNetwork] ++ on smfMeetsReplacement [nsacOnReplacement] ++ ends)
  ++ story 1200 "Sli1r2c0" (know [isUe, timeSaysUnavailable] ++ on ueReadsTimeValidity [dropsTimedFromAllowed] ++ ends)
  ++ story 1300 "Sli1r2c1" (know [isUe, timeSaysUnavailable] ++ on ueReadsTimeValidity [deletesTimedAltEntry] ++ ends)
  ++ story 1400 "Sli1r2c2" (know [isUe, timeSaysUnavailable, timeSaysNeverAgain] ++ on ueReadsTimeValidity [dropsTimedFromConfigured] ++ ends)
  ++ story 1500 "Sli1r3c0" (know [isUe, timeSaysUnavailable] ++ on ueReadsTimeValidity [] [requestsTimedSlice] ++ ends)
  ++ story 1600 "Sli1r4c0" (know [isUe, timeSaysAvailable] ++ lack [timeSaysUnavailable] ++ on ueReadsTimeValidity [requestsTimedSlice] ++ ends)
  ++ story 1700 "Sli1r5c0" (know [isNetwork, inRequested, saidTimeValidity, willReturn] ++ on nwMeetsUnavailableSlice [configuredWithTimed] ++ ends)
  ++ story 1800 "Sli1r5c1" (know [isNetwork, inRequested, saidTimeValidity] ++ lack [willReturn] ++ on nwMeetsUnavailableSlice [configuredWithoutTimed] ++ ends)
  ++ story 1900 "Sli1r5c2" (know [isNetwork, inRequested] ++ lack [saidTimeValidity] ++ on nwMeetsUnavailableSlice [rejectsTimedForArea] ++ ends)
  ++ story 2000 "Sli1r5c3" (know [isNetwork, inUesAllowed, saidTimeValidity] ++ on nwMeetsUnavailableSlice [dropsTimedLocally] ++ ends)
  ++ story 2100 "Sli1r5c4" (know [isNetwork, inUesAllowed] ++ lack [saidTimeValidity] ++ on nwMeetsUnavailableSlice [commandsTimedRejected] ++ ends)
  ++ story 2200 "Sli1r6c0" (know [isNetwork, subscribedSlice] ++ lack [saidTimeValidity] ++ on nwSliceBackInTime [commandsTimedAllowed] ++ ends)
  ++ story 2300 "Sli1r7c0" (know [isNetwork, saidTimeValidity] ++ on nwTimeValidityChanges [commandsNewTimeValidity] ++ ends)

def genSliceFeatures1Subject : Subject where
  title := "Network slice replacement, time validity, usage control, NS-AoS and partial slices, part 2"
  members := [⟨dropsReplacedOutsideAos.watch⟩, ⟨mayNsacOnReplacement.watch⟩, ⟨usesTimeValidity.watch⟩, ⟨noTimedRequest.watch⟩, ⟨mayRequestTimed.watch⟩, ⟨handlesUnavailableSlice.watch⟩, ⟨restoresTimedSlice.watch⟩, ⟨mayUpdateTimeValidity.watch⟩]
  scenario := genSliceFeatures1Scenario
  together := Or.inr (by decide +kernel)

def genSliceFeatures2Scenario : List Event :=
  story 1000 "Sli2r0c0" (know [isUe] ++ on ueAppliesTimeValidity [timeValidityWholeNetwork] ++ ends)
  ++ story 1100 "Sli2r1c0" (know [isUe, usageControlOn] ++ on sliceInactivityStarts [startsInactivityTimer] ++ ends)
  ++ story 1200 "Sli2r2c0" (know [isUe, inactivityRuns] ++ on sliceSessionComes [stopsInactivityTimer] ++ ends)
  ++ story 1300 "Sli2r3c0" (know [isUe, valueIsZero, inactivityRuns] ++ on inactivityValueComes [stopsInactivityTimer] ++ ends)
  ++ story 1400 "Sli2r3c1" (know [isUe] ++ on inactivityValueComes [updatesInactivityValue] ++ ends)
  ++ story 1500 "Sli2r4c0" (know [isNetwork, valueIsZero, inactivityRuns] ++ on inactivityValueComes [stopsInactivityTimer] ++ ends)
  ++ story 1600 "Sli2r5c0" (know [isNetwork] ++ on nwInactivityValueChanges [updatesInactivityValue] ++ ends)
  ++ story 1700 "Sli2r6c0" (know [isNetwork] ++ on nwInactivityValueChanges [givesNewInactivityValue] ++ ends)
  ++ story 1800 "Sli2r7c0" (know [isNetwork, saidUsageControl] ++ on nwOffersOnDemand [givesOnDemand] ++ ends)

def genSliceFeatures2Subject : Subject where
  title := "Network slice replacement, time validity, usage control, NS-AoS and partial slices, part 3"
  members := [⟨timeValidityScope.watch⟩, ⟨startsSliceInactivity.watch⟩, ⟨stopsSliceInactivity.watch⟩, ⟨takesInactivityValue.watch⟩, ⟨nwStopsOnZero.watch⟩, ⟨updatesStoredInactivity.watch⟩, ⟨mayGiveInactivityValue.watch⟩, ⟨mayGiveOnDemand.watch⟩]
  scenario := genSliceFeatures2Scenario
  together := Or.inr (by decide +kernel)

def genSliceFeatures3Scenario : List Event :=
  story 1000 "Sli3r0c0" (know [isNetwork, supportsUsageControl] ++ on nwInactivityExpires [dropsSliceLocally] ++ ends)
  ++ story 1100 "Sli3r0c1" (know [isNetwork] ++ lack [supportsUsageControl] ++ on nwInactivityExpires [commandsAllowedWithout] ++ ends)
  ++ story 1200 "Sli3r0c2" (know [isNetwork, supportsUsageControl, expiredInAlt] ++ on nwInactivityExpires [deletesAltEntryNw] ++ ends)
  ++ story 1300 "Sli3r1c0" (know [isNetwork, supportsUsageControl] ++ on nwInactivityExpires [commandsNewAllowed] ++ ends)
  ++ story 1400 "Sli3r2c0" (know [isUe] ++ on ueInactivityExpires [dropsSliceLocally] ++ ends)
  ++ story 1500 "Sli3r2c1" (know [isUe, sliceInAlternative] ++ on ueInactivityExpires [deletesAlternativeEntry] ++ ends)
  ++ story 1600 "Sli3r3c0" (know [isUe, onDemandToo] ++ on ueDropsConfiguredSlice [deletesOnDemandToo] ++ ends)
  ++ story 1700 "Sli3r4c0" (know [isUe, cellListed] ++ on ueLocatesInAos [considersInsideAos] ++ ends)
  ++ story 1800 "Sli3r4c1" (know [isUe] ++ lack [cellListed] ++ on ueLocatesInAos [considersOutsideAos] ++ ends)
  ++ story 1900 "Sli3r5c0" (know [isUe, insideNsAos, aosSliceRejectedHere] ++ on ueRequestsAosSlice [requestsAosSlice] ++ ends)
  ++ story 2000 "Sli3r6c0" (know [isNetwork, ueOutsideAos] ++ on nwMeetsAos [givesAllowedWithoutAos] ++ ends)
  ++ story 2100 "Sli3r6c1" (know [isNetwork, ueOutsideAos] ++ on nwMeetsAos [asksSmfAosRelease] ++ ends)
  ++ story 2200 "Sli3r6c2" (know [isNetwork, insideNsAos] ++ on nwMeetsAos [givesAllowedWithAos] ++ ends)
  ++ story 2300 "Sli3r7c0" (know [isNetwork, ueOutsideAos] ++ on nwGetsAosSession [congestsAosSlice] ++ ends)

def genSliceFeatures3Subject : Subject where
  title := "Network slice replacement, time validity, usage control, NS-AoS and partial slices, part 4"
  members := [⟨expiresInAmf.watch⟩, ⟨mayTellExpiry.watch⟩, ⟨expiresInUe.watch⟩, ⟨onDemandFollowsConfigured.watch⟩, ⟨locatesInAos.watch⟩, ⟨mayRequestInsideAos.watch⟩, ⟨mayAdjustByAos.watch⟩, ⟨mayCongestAos.watch⟩]
  scenario := genSliceFeatures3Scenario
  together := Or.inr (by decide +kernel)

def genSliceFeatures4Scenario : List Event :=
  story 1000 "Sli4r0c0" (know [isNetwork] ++ on nwGivesLocationValidity [locationValidityFor3gpp] ++ ends)
  ++ story 1100 "Sli4r1c0" (know [isNetwork, allowedHereNotEverywhere, partialNeedsNssaa, nssaaAhead] ++ lack [forOnboarding] ++ on nwPlacesPartialSlice [putsPartialInPending] ++ ends)
  ++ story 1200 "Sli4r1c1" (know [isNetwork, allowedHereNotEverywhere, partialNeedsNssaa, nssaaPassed] ++ lack [forOnboarding] ++ on nwPlacesPartialSlice [putsInPartAllowed] ++ ends)
  ++ story 1300 "Sli4r1c2" (know [isNetwork, allowedHereNotEverywhere] ++ lack [partialNeedsNssaa, nsacMaxUes, forOnboarding] ++ on nwPlacesPartialSlice [putsInPartAllowed] ++ ends)
  ++ story 1400 "Sli4r1c3" (know [isNetwork, rejectedHereNotEverywhere, partialNeedsNssaa, nssaaSkipped] ++ lack [forOnboarding] ++ on nwPlacesPartialSlice [putsInPartRejected] ++ ends)
  ++ story 1500 "Sli4r1c4" (know [isNetwork, rejectedHereNotEverywhere, partialNeedsNssaa, nssaaAhead] ++ lack [forOnboarding] ++ on nwPlacesPartialSlice [putsPartialInPending] ++ ends)
  ++ story 1600 "Sli4r1c5" (know [isNetwork, rejectedHereNotEverywhere, partialNeedsNssaa, nssaaPassed] ++ lack [forOnboarding] ++ on nwPlacesPartialSlice [putsInEitherPartial] ++ ends)
  ++ story 1700 "Sli4r1c6" (know [isNetwork, rejectedHereNotEverywhere, inactivityOnAmf] ++ lack [partialNeedsNssaa, nsacMaxUes, forOnboarding] ++ on nwPlacesPartialSlice [putsInPartRejected] ++ ends)
  ++ story 1800 "Sli4r1c7" (know [isNetwork, rejectedHereNotEverywhere] ++ lack [inactivityOnAmf, partialNeedsNssaa, nsacMaxUes, forOnboarding] ++ on nwPlacesPartialSlice [putsInEitherPartial] ++ ends)
  ++ story 1900 "Sli4r2c0" (know [isNetwork, allowedHereNotEverywhere, nsacMaxUes] ++ lack [partialNeedsNssaa, forOnboarding] ++ on nwPlacesPartialSlice [allowsAndShrinksArea] ++ ends)
  ++ story 2000 "Sli4r2c1" (know [isNetwork, rejectedHereNotEverywhere, nsacMaxUes] ++ lack [partialNeedsNssaa, forOnboarding] ++ on nwPlacesPartialSlice [putsInPartRejected] ++ ends)
  ++ story 2100 "Sli4r3c0" (know [isNetwork, forOnboarding] ++ on nwPlacesPartialSlice [] [putsInPartAllowed] ++ ends)
  ++ story 2200 "Sli4r3c1" (know [isNetwork, forOnboarding] ++ on nwPlacesPartialSlice [] [putsInPartRejected] ++ ends)
  ++ story 2300 "Sli4r3c2" (know [isNetwork, forOnboarding] ++ on nwPlacesPartialSlice [] [putsInEitherPartial] ++ ends)
  ++ story 2400 "Sli4r4c0" (know [isNetwork] ++ on nwPartialChanges [givesNewPartial] ++ ends)
  ++ story 2500 "Sli4r5c0" (know [isUe, getsPartAllowed] ++ on ueGetsPartialLists [treatsPartAllowedAsAllowed] ++ ends)
  ++ story 2600 "Sli4r5c1" (know [isUe, getsPartRejected] ++ on ueGetsPartialLists [storesPartRejected] ++ ends)
  ++ story 2700 "Sli4r6c0" (know [isUe] ++ on ueRequestsPartialRejected [] [requestsPartRejectedSlice] ++ ends)
  ++ story 2800 "Sli4r7c0" (know [isNetwork] ++ on nwAllocatesAllowed [allowedNotEmpty] ++ ends)

def genSliceFeatures4Subject : Subject where
  title := "Network slice replacement, time validity, usage control, NS-AoS and partial slices, part 5"
  members := [⟨aosFor3gppOnly.watch⟩, ⟨placesPartialSlice.watch⟩, ⟨partialUnderNsac.watch⟩, ⟨noPartialForOnboarding.watch⟩, ⟨givesChangedPartial.watch⟩, ⟨takesPartialLists.watch⟩, ⟨noRequestWherePartRejected.watch⟩, ⟨keepsOneAllowed.watch⟩]
  scenario := genSliceFeatures4Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
