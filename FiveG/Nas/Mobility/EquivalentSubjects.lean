import FiveG.Nas.Mobility.Equivalent
import FiveG.Nas.Story

/-! The subjects of lists of equivalent PLMNs and SNPNs, and abnormal cases in the UE (24.501 5.3.14, 5.3.14A, 5.3.15, 5.3.15A). -/
namespace FiveG.Nas

def mmEquivalent0Scenario : List Event :=
  story 1000 "Q0r0c0u" (know [isUe] ++ on keepsEquivalentList [storesEquivalentPlmns] ++ ends)
  ++ story 1100 "Q0r0c1u" (know [isUe] ++ lack [dualRegistration] ++ on keepsEquivalentList [sharesWithOtherSublayers] ++ ends)
  ++ story 1200 "Q0r0c2u" (know [isUe, differentPlmnsPerAccess] ++ on keepsEquivalentList [storesNon3gppEquivalents] ++ ends)
  ++ story 1300 "Q0r1c0u" (know [isUe] ++ lack [snpnMode] ++ on registrationEnds [updatesEquivalentList, listIsDownloadedPlusPlmn] ++ ends)
  ++ story 1400 "Q0r2c0u" (know [isUe] ++ on switchOffComes [] [deletes equivalentPlmns, deletes equivalentSnpns] ++ ends)
  ++ story 1500 "Q0r3c0u" (know [isUe] ++ on usimRemovedOrEmergencyDeregistered [deletes equivalentPlmns] ++ ends)
  ++ story 1600 "Q0r3c1u" (know [isUe, supportsEquivalentSnpns] ++ on usimRemovedOrEmergencyDeregistered [deletes equivalentSnpns] ++ ends)
  ++ story 1700 "Q0r4c0u" (know [isUe, supportsEquivalentSnpns] ++ on entryUpdated [deletes equivalentSnpns] ++ ends)
  ++ story 1800 "Q0r5c0u" (know [isUe] ++ on storesEquivalentEntries [] [storesMoreThan16] ++ ends)
  ++ story 1900 "Q0r6c0u" (know [isUe] ++ on capabilityMoment [mayHaveEquivalentSnpns] ++ ends)
  ++ story 2000 "Q0r7c0u" (know [isUe, supportsEquivalentSnpns] ++ on keepsEquivalentList [storesEquivalentSnpns] ++ ends)
  ++ story 2100 "Q0r7c1u" (know [isUe, supportsEquivalentSnpns, differentSnpnsPerAccess] ++ on keepsEquivalentList [storesNon3gppSnpnEquivalents] ++ ends)

def mmEquivalent0Subject : Subject where
  title := "5GMM: equivalent networks and abnormal cases, part 1"
  members := [⟨storesEquivalentPlmnList.watch⟩, ⟨equivalentListAtRegistrationEnd.watch⟩, ⟨keepsEquivalentsAtSwitchOff.watch⟩, ⟨dropsEquivalentList.watch⟩, ⟨dropsSnpnListOnEntryUpdate.watch⟩, ⟨atMost16Equivalents.watch⟩, ⟨maySupportEquivalentSnpns.watch⟩, ⟨storesEquivalentSnpnList.watch⟩]
  scenario := mmEquivalent0Scenario
  together := Or.inr (by decide +kernel)

def mmEquivalent1Scenario : List Event :=
  story 1000 "Q1r0c0u" (know [isUe, supportsEquivalentSnpns, snpnMode] ++ on registrationEnds [updatesSnpnList, snpnListIsProvidedPlusSnpn] ++ ends)
  ++ story 1100 "Q1r1c0u" (know [isUe] ++ on rerunsAfterFailure [retransmitsUplink] ++ ends)
  ++ story 1200 "Q1r2c0u" (know [isUe] ++ on gutiDeleted [deletes guti5g] ++ ends)
  ++ story 1300 "Q1r3c0u" (know [isUe, lastRegistrationN1] ++ on gutiDeleted [setsNotUpdated, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered] ++ ends)
  ++ story 1400 "Q1r4c0u" (know [isUe, lastRegistrationN1, statusSetNotUpdated] ++ on gutiDeleted [storesStatusAs51322] ++ ends)

def mmEquivalent1Subject : Subject where
  title := "5GMM: equivalent networks and abnormal cases, part 2"
  members := [⟨snpnListAtRegistrationEnd.watch⟩, ⟨mayRetransmitAfterFailure.watch⟩, ⟨deletesGutiWhenLost.watch⟩, ⟨shouldResetAfterGutiLoss.watch⟩, ⟨storesStatusAfterGutiLoss.watch⟩]
  scenario := mmEquivalent1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
