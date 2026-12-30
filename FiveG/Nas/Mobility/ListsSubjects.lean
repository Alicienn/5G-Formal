import FiveG.Nas.Mobility.Lists
import FiveG.Nas.Story

/-! The subjects of local emergency numbers, lists of 5GS forbidden tracking areas and forbidden PLMN lists (24.501 5.3.12, 5.3.12A, 5.3.13, 5.3.13A). -/
namespace FiveG.Nas

def mmLists0Scenario : List Event :=
  story 1000 "S0r0c0n" (know [isNetwork, acceptsInPlmn] ++ on fillsMessage [putsEmergencyList, putsExtendedList] ++ ends)
  ++ story 1100 "S0r0c1n" (know [isNetwork, acceptsInSnpn] ++ on fillsMessage [putsExtendedList] ++ ends)
  ++ story 1200 "S0r1c0n" (know [isNetwork, acceptsInSnpn, puttingExtendedList] ++ on fillsMessage [eenlvOnlyPlmn] ++ ends)
  ++ story 1300 "S0r2c0u" (know [isUe, hasEmergencyListIe] ++ lack [viaNon3gppAccept] ++ on getsEmergencyLists [replacesLocalList, givesListsUp] ++ ends)
  ++ story 1400 "S0r2c1u" (know [isUe, hasExtendedListIe] ++ lack [viaNon3gppAccept] ++ on getsEmergencyLists [replacesExtendedList, givesListsUp] ++ ends)
  ++ story 1500 "S0r3c0u" (know [isUe, hasEmergencyListIe] ++ lack [viaNon3gppAccept] ++ on getsEmergencyLists [localInCountry] ++ ends)
  ++ story 1600 "S0r3c2u" (know [isUe, hasExtendedListIe, eenlvCountry] ++ lack [viaNon3gppAccept, inSnpnNow] ++ on getsEmergencyLists [extendedInCountry] ++ ends)
  ++ story 1700 "S0r3c3u" (know [isUe, hasExtendedListIe] ++ lack [viaNon3gppAccept, inSnpnNow, eenlvCountry] ++ on getsEmergencyLists [extendedInPlmn] ++ ends)
  ++ story 1800 "S0r4c0u" (know [isUe] ++ lack [viaNon3gppAccept, hasEmergencyListIe, otherCountryRegistered] ++ on getsEmergencyLists [keepsStoredLists] ++ ends)
  ++ story 1900 "S0r4c2u" (know [isUe, networkChanged] ++ lack [viaNon3gppAccept, hasExtendedListIe, lastEenlvOnlyPlmn, otherCountryRegistered] ++ on getsEmergencyLists [keepsStoredLists] ++ ends)
  ++ story 2000 "S0r4c3u" (know [isUe, networkChanged, lastEenlvOnlyPlmn] ++ lack [viaNon3gppAccept, hasExtendedListIe] ++ on getsEmergencyLists [deletes extendedList] ++ ends)
  ++ story 2100 "S0r5c0u" (know [isUe] ++ on switchOffOrUsimRemoval [deletes localList, deletes extendedList] ++ ends)
  ++ story 2200 "S0r6c0u" (know [isUe] ++ on storesEntries [storesTenAndTwenty] ++ ends)
  ++ story 2300 "S0r7c0u" (know [isUe, viaNon3gppAccept] ++ lack [countryKnown, storedViaNon3gpp, notRegisteredOver3gpp] ++ on getsEmergencyLists [keepsStoredLists] ++ ends)
  ++ story 2400 "S0r7c1u" (know [isUe, viaNon3gppAccept, countryKnown] ++ lack [not3gppInCountry, storedViaNon3gpp, notRegisteredOver3gpp] ++ on getsEmergencyLists [keepsStoredLists] ++ ends)

def mmLists0Subject : Subject where
  title := "5GMM: emergency numbers and forbidden lists, part 1"
  members := [⟨mayGiveEmergencyLists.watch⟩, ⟨snpnExtendedOnlyPlmn.watch⟩, ⟨storesEmergencyLists.watch⟩, ⟨emergencyListValidity.watch⟩, ⟨keepsListsWhenAbsent.watch⟩, ⟨dropsListsAtSwitchOff.watch⟩, ⟨storesTenAndTwentyNumbers.watch⟩, ⟨ignoresNon3gppLists.watch⟩]
  scenario := mmLists0Scenario
  together := Or.inr (by decide +kernel)

def mmLists1Scenario : List Event :=
  story 1000 "S1r0c0u" (know [isUe, viaNon3gppAccept, countryKnown, not3gppInCountry, mccOfCountry] ++ on getsEmergencyLists [storesNon3gppLists] ++ ends)
  ++ story 1100 "S1r0c1u" (know [isUe, viaNon3gppAccept, hasEmergencyListIe, storedViaNon3gpp] ++ on getsEmergencyLists [replacesLocalList] ++ ends)
  ++ story 1200 "S1r0c2u" (know [isUe, viaNon3gppAccept, hasExtendedListIe, storedViaNon3gpp] ++ on getsEmergencyLists [replacesExtendedList] ++ ends)
  ++ story 1300 "S1r1c0u" (know [isUe, viaNon3gppAccept, hasExtendedListIe, notRegisteredOver3gpp, otherPlmnThanStored, storedEenlvOnlyPlmn] ++ on getsEmergencyLists [replacesExtendedList] ++ ends)
  ++ story 1400 "S1r1c1u" (know [isUe, viaNon3gppAccept, notRegisteredOver3gpp, otherPlmnThanStored, storedEenlvOnlyPlmn] ++ lack [hasExtendedListIe] ++ on getsEmergencyLists [deletes extendedList] ++ ends)
  ++ story 1500 "S1r1c2u" (know [isUe, viaNon3gppAccept, notRegisteredOver3gpp, countryKnown, otherCountryKnown] ++ lack [hasExtendedListIe] ++ on getsEmergencyLists [deletes extendedList] ++ ends)
  ++ story 1600 "S1r2c0u" (know [isUe] ++ lack [snpnMode] ++ on keepsForbiddenLists [keepsBothLists, perAccessLists] ++ ends)
  ++ story 1700 "S1r2c1u" (know [isUe, snpnMode] ++ on keepsForbiddenLists [perSnpnLists, perAccessLists] ++ ends)
  ++ story 1800 "S1r2c2u" (know [isUe, snpnMode, supportsHolderOrEquivalents] ++ on keepsForbiddenLists [perSubscriptionLists] ++ ends)
  ++ story 1900 "S1r3c0u" (know [isUe] ++ on erasesForbiddenTrigger [erasesForbidden] ++ ends)
  ++ story 2000 "S1r3c1u" (know [isUe, via3gpp] ++ on erasesForbiddenTrigger [erasesForbidden, selectsCellAgain] ++ ends)
  ++ story 2100 "S1r4c0u" (know [isUe] ++ lack [snpnMode, registeredForEmergency] ++ on getsTaAllowed [removesFromForbidden] ++ ends)
  ++ story 2200 "S1r4c1u" (know [isUe, snpnMode] ++ lack [registeredForEmergency] ++ on getsTaAllowed [removesForSelectedSnpn] ++ ends)
  ++ story 2300 "S1r5c0u" (know [isUe, localizedEnabled] ++ lack [registeredForEmergency] ++ on localizedValidityBecomesMet [removesValidityTas] ++ ends)
  ++ story 2400 "S1r6c0u" (know [isUe, registeredForEmergency] ++ on getsTaAllowed [] [removesFromForbidden, removesForSelectedSnpn] ++ ends)
  ++ story 2500 "S1r7c0u" (know [isUe, registeredForEmergency] ++ on localizedValidityBecomesMet [] [removesValidityTas] ++ ends)

def mmLists1Subject : Subject where
  title := "5GMM: emergency numbers and forbidden lists, part 2"
  members := [⟨storesNon3gppListsInCountry.watch⟩, ⟨replacesPlmnOnlyList.watch⟩, ⟨keepsForbiddenTaLists.watch⟩, ⟨erasesForbiddenTaLists.watch⟩, ⟨allowedTaLeavesForbidden.watch⟩, ⟨validityMetLeavesForbidden.watch⟩, ⟨emergencyKeepsForbidden.watch⟩, ⟨emergencyKeepsForbiddenOnValidity.watch⟩]
  scenario := mmLists1Scenario
  together := Or.inr (by decide +kernel)

def mmLists2Scenario : List Event :=
  story 1000 "S2r0c0u" (know [isUe, over3gppN1] ++ on getsForbiddingCause [updatesSuitableList] ++ ends)
  ++ story 1100 "S2r0c1u" (know [isUe, overWirelineNode, cause12or13] ++ on getsForbiddingCause [updatesSuitableList] ++ ends)
  ++ story 1200 "S2r1c0u" (know [isUe, over3gppN1] ++ on getsForbiddenTaiIe [addsOwnTais] ++ ends)
  ++ story 1300 "S2r2c0u" (know [isUe, over3gppN1] ++ on getsForbiddenTaiIe [] [addsOtherTais] ++ ends)
  ++ story 1400 "S2r3c0u" (know [isUe] ++ on getsEpsBearerWithSlice [removesFromRoaming] ++ ends)
  ++ story 1500 "S2r4c0u" (know [isUe] ++ on insertsForbiddenTa [holds40] ++ ends)
  ++ story 1600 "S2r4c1u" (know [isUe, listFull] ++ on insertsForbiddenTa [deletesOldestEntry] ++ ends)
  ++ story 1700 "S2r5c0u" (know [isUe] ++ on forbiddenPlmnLists [usesSharedForbiddenList, usesNon3gppForbiddenList] ++ ends)
  ++ story 1800 "S2r6c0u" (know [isUe] ++ on snpnModeToggled [] [dropsForbiddenPlmns] ++ ends)

def mmLists2Subject : Subject where
  title := "5GMM: emergency numbers and forbidden lists, part 3"
  members := [⟨updatesForbiddenOnCause.watch⟩, ⟨storesOwnForbiddenTais.watch⟩, ⟨ignoresOtherForbiddenTais.watch⟩, ⟨mayLeaveForbiddenOnEpsBearer.watch⟩, ⟨forbiddenListsFull.watch⟩, ⟨forbiddenPlmnListsPerAccess.watch⟩, ⟨forbiddenPlmnsKeptInSnpnMode.watch⟩]
  scenario := mmLists2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
