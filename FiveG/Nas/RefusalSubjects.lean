import FiveG.Nas.Story

/-! The subjects of the causes for which the network refuses a UE, in the de-registration that it starts (24.501 5.5.2.3): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas

/-- In a PLMN, in an SNPN with and without equivalent SNPNs, during onboarding; then the UE is switched off and considers the USIM as valid again. -/
def illegalScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration, supportsOtherAccess]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 3))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates usimFor5gs, deletes equivalentPlmns, (enters noSupi).over .gpp, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsTaiList, asDetachRequest eKsi, invalidates usimForNonEps, performs otherAccessLikewise]
    ++ on isOff [revalidates usimFor5gs, revalidates usimForNonEps]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, snpnMode, snpnCell, akaInSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 3))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntry, invalidates usimForSnpn, deletes equivalentSnpns, (enters noSupi).over .gpp]
    ++ on isOff [revalidates subscriberEntry, revalidates usimForSnpn]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, snpnMode, snpnCell, supportsEquivalentSnpns]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 3))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntryFor3gpp, deletes equivalentSnpns, (enters noSupi).over .gpp]
    ++ on isOff [revalidates subscriberEntryFor3gpp]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, snpnMode, snpnCell, registeredForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 3))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, stores snpnPermanentlyOnboarding, (enters plmnSearch).over .gpp, performs snpnSelectionAny]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, singleRegistration, supportsOtherAccess]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 7))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates usimFor5gs, (enters noSupi).over .gpp, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, performs otherAccessLikewise]
    ++ on isOff [revalidates usimFor5gs]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, snpnMode, snpnCell, akaInSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 7))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntry, invalidates usimForSnpn, (enters noSupi).over .gpp]
    ++ on isOff [revalidates subscriberEntry, revalidates usimForSnpn]
    ++ ends)
  ++  story 7000 "UE7" (know [isUe, registered .gpp, snpnMode, snpnCell, supportsEquivalentSnpns]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 7))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntryFor3gpp, (enters noSupi).over .gpp]
    ++ on isOff [revalidates subscriberEntryFor3gpp]
    ++ ends)
  ++  story 8000 "UE8" (know [isUe, registered .gpp, snpnMode, snpnCell, registeredForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 7))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, stores snpnPermanentlyOnboarding, (enters plmnSearch).over .gpp, performs snpnSelectionAny]
    ++ ends)

def illegalSubject : Subject where
  title := "NAS: the network refuses the UE, #3, #6 and #7"
  members := [⟨usimInvalidFor5gs.watch⟩, ⟨usimInvalidForNonEps.watch⟩, ⟨usimInvalidForSnpn.watch⟩, ⟨entryInvalid.watch⟩, ⟨entryInvalidFor3gpp.watch⟩, ⟨illegalStatus.watch⟩,
    ⟨illegalUsim.watch⟩, ⟨illegalEntry.watch⟩, ⟨illegalEntryFor3gpp.watch⟩, ⟨illegalUsimInSnpn.watch⟩, ⟨illegalPlmns.watch⟩, ⟨illegalSnpns.watch⟩,
    ⟨illegalNoSupi.watch⟩, ⟨illegalEmm.watch⟩, ⟨illegalNonEps.watch⟩, ⟨illegalOnboarding.watch⟩, ⟨illegalOtherAccess.watch⟩, ⟨noServicesStatus.watch⟩,
    ⟨noServicesUsim.watch⟩, ⟨noServicesEntry.watch⟩, ⟨noServicesEntryFor3gpp.watch⟩, ⟨noServicesUsimInSnpn.watch⟩, ⟨noServicesNoSupi.watch⟩, ⟨noServicesEmm.watch⟩,
    ⟨noServicesOnboarding.watch⟩, ⟨noServicesOtherAccess.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := illegalScenario
  together := Or.inr (by decide +kernel)

/-- With and without a disaster return wait range, T3245, single-registration mode; for both accesses; in a PLMN and in an SNPN. -/
def noPlmnScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth, singleRegistration, supportsOtherAccessToSamePlmn, usesT3245, supportsMint]
    ++ on (receives .gpp (networkRequest false [.gpp, .non] (causeIe 11 ++ tlv 0x2c [1, 2]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, resets registrationCounter, (enters plmnSearch).over .gpp, performs plmnSelection, (enters limitedService).over .non, performs networkSelection, stores plmnForbidden, starts t3245, performs t3245Handling, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, performs otherAccessLikewise, deletes waitRange, stores waitRange]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp]
    ++ lack [usesT3245, supportsMint]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 11 ++ tlv 0x2c [1, 2]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, resets registrationCounter, (enters plmnSearch).over .gpp, performs plmnSelection, stores plmnForbidden] [starts t3245, stores waitRange]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, singleRegistration]
    ++ lack [samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 12))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, deletes guti5g, deletes ngKsi, (enters limitedService).over .gpp, stores currentTaiRegional, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 12 ++ tlv 0x1e [0, 0, 0xf1, 0x10, 0, 0, 1]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters limitedService).over .gpp] [deletes guti5g, deletes ngKsi, stores currentTaiRegional]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, snpnMode, snpnCell, localizedSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 12))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters limitedService).over .gpp, stores currentTaiRegionalSnpn, stores currentTaiRegionalGin] [stores currentTaiRegional]
    ++ ends)

def noPlmnSubject : Subject where
  title := "NAS: the network refuses the PLMN or the tracking area, #11 and #12"
  members := [⟨noPlmnStatus.watch⟩, ⟨noPlmnSearch.watch⟩, ⟨noPlmnSearchNon3gpp.watch⟩, ⟨noPlmnForbids.watch⟩, ⟨noPlmnT3245.watch⟩, ⟨noPlmnNoT3245.watch⟩,
    ⟨noPlmnEmm.watch⟩, ⟨noPlmnOtherAccess.watch⟩, ⟨noPlmnWaitRange.watch⟩, ⟨noPlmnNoWaitRange.watch⟩, ⟨noAreaStatus.watch⟩, ⟨noAreaForgetsArea.watch⟩,
    ⟨noAreaForgetsIds.watch⟩, ⟨noAreaKeepsIds.watch⟩, ⟨noAreaLimited.watch⟩, ⟨noAreaStoresTai.watch⟩, ⟨noAreaLeavesTai.watch⟩, ⟨noAreaStoresTaiOfSnpn.watch⟩,
    ⟨noAreaStoresTaiWithGins.watch⟩, ⟨noAreaEmm.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noPlmnScenario
  together := Or.inr (by decide +kernel)

/-- Tracking areas where roaming is not allowed, cells that are not suitable, places where the PLMN may not operate. -/
def noRoamingScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration, supportsMint]
    ++ lack [samePlmnOnBoth, forbiddenPlmn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 13 ++ tlv 0x2c [1, 2]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, deletes guti5g, deletes ngKsi, deletes equivalentPlmns, (enters plmnSearch).over .gpp, performs plmnOrSnpnSelection, stores currentTaiRoaming, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, deletes waitRange, stores waitRange]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth, singleRegistration, forbiddenPlmn, supportsMint]
    ++ on (receives .gpp (networkRequest false [.gpp, .non] (causeIe 13 ++ tlv 0x1d [0, 0, 0xf1, 0x10, 0, 0, 1] ++ tlv 0x2c [1, 2]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters plmnSearch).over .gpp, performs plmnOrSnpnSelection, (enters limitedService).over .non, performs networkSelection, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter] [deletes guti5g, deletes ngKsi, deletes equivalentPlmns, deletes equivalentSnpns, stores currentTaiRoaming, stores waitRange]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, snpnMode, snpnCell, localizedSnpn]
    ++ lack [samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 13))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, deletes guti5g, deletes ngKsi, deletes equivalentSnpns, (enters plmnSearch).over .gpp, performs plmnOrSnpnSelection, stores currentTaiRoamingSnpn, stores currentTaiRoamingGin] [stores currentTaiRoaming]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, singleRegistration]
    ++ lack [samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 15))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, deletes guti5g, deletes ngKsi, (enters limitedService).over .gpp, performs cellSearch, stores currentTaiRoaming, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 15 ++ tlv 0x63 [0, 8]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters limitedService).over .gpp, performs cellSearch, stores utilizationWithPlmn] [deletes guti5g, deletes ngKsi, stores currentTaiRoaming]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, snpnMode, snpnCell, localizedSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 15))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters limitedService).over .gpp, performs cellSearch, stores currentTaiRoamingSnpn, stores currentTaiRoamingGin] [stores currentTaiRoaming]
    ++ ends)
  ++  story 7000 "UE7" (know [isUe, registered .gpp, singleRegistration, satelliteAccess]
    ++ lack [samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 78))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, deletes guti5g, deletes ngKsi, deletes equivalentPlmns, stores plmnAtLocation, starts locationTimer, (enters plmnSearch).over .gpp, performs plmnSelection, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
    ++ ends)
  ++  story 8000 "UE8" (know [isUe, registered .gpp, satelliteFeatures, samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 78))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, stores lspPlmnAtLocation, starts locationTimer, (enters plmnSearch).over .gpp, performs plmnSelection] [deletes guti5g, deletes ngKsi, deletes equivalentPlmns]
    ++ ends)

def noRoamingSubject : Subject where
  title := "NAS: the network refuses the place, #13, #15 and #78"
  members := [⟨noRoamingStatus.watch⟩, ⟨noRoamingForgetsArea.watch⟩, ⟨noRoamingForgetsIds.watch⟩, ⟨noRoamingKeepsIds.watch⟩, ⟨noRoamingForgetsPlmns.watch⟩, ⟨noRoamingForgetsSnpns.watch⟩,
    ⟨noRoamingKeepsPlmns.watch⟩, ⟨noRoamingSearch.watch⟩, ⟨noRoamingSearchNon3gpp.watch⟩, ⟨noRoamingStoresTai.watch⟩, ⟨noRoamingLeavesTai.watch⟩, ⟨noRoamingStoresTaiOfSnpn.watch⟩,
    ⟨noRoamingStoresTaiWithGins.watch⟩, ⟨noRoamingEmm.watch⟩, ⟨noRoamingWaitRange.watch⟩, ⟨noRoamingNoWaitRange.watch⟩, ⟨noCellStatus.watch⟩, ⟨noCellForgetsArea.watch⟩,
    ⟨noCellForgetsIds.watch⟩, ⟨noCellKeepsIds.watch⟩, ⟨noCellLimited.watch⟩, ⟨noCellStoresTai.watch⟩, ⟨noCellLeavesTai.watch⟩, ⟨noCellStoresTaiOfSnpn.watch⟩,
    ⟨noCellStoresTaiWithGins.watch⟩, ⟨noCellUtilization.watch⟩, ⟨noCellEmm.watch⟩, ⟨notHereStatus.watch⟩, ⟨notHereForgetsArea.watch⟩, ⟨notHereForgetsIds.watch⟩,
    ⟨notHereKeepsIds.watch⟩, ⟨notHereForgetsPlmns.watch⟩, ⟨notHereKeepsPlmns.watch⟩, ⟨notHereSatellite.watch⟩, ⟨notHereTerrestrial.watch⟩, ⟨notHereSearch.watch⟩,
    ⟨notHereEmm.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noRoamingScenario
  together := Or.inr (by decide +kernel)

/-- In a PLMN, and in SNPNs of each sort. -/
def noIabScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, iabNode, singleRegistration, usesT3245]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, deletes equivalentPlmns, (enters plmnSearch).over .gpp, performs plmnSelection, stores plmnForbidden, starts t3245, performs t3245Handling, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, iabNode]
    ++ lack [usesT3245]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, deletes equivalentPlmns, (enters plmnSearch).over .gpp, performs plmnSelection, stores plmnForbidden] [starts t3245]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, iabNode, snpnMode, snpnCell]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, (enters plmnSearch).over .gpp, performs snpnSelection, stores snpnTemporarily]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, iabNode, snpnMode, snpnCell, supportsCredentialsHolder]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, (enters plmnSearch).over .gpp, performs snpnSelection, stores snpnTemporarilyEntry, stores snpnTemporarilyGin]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, iabNode, snpnMode, snpnCell, localizedSnpn, localizedServicesEnabled]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, (enters plmnSearch).over .gpp, performs snpnSelection, stores snpnTemporarilyLocalized, stores snpnTemporarilyLocalizedGin]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, iabNode, snpnMode, snpnCell, registeringForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, (enters plmnSearch).over .gpp, performs snpnSelection, stores snpnTemporarilyOnboarding]
    ++ ends)
  ++  story 7000 "UE7" (know [isUe, registered .gpp, registeredForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 93))) [sends .gpp ueAccept, deletes rejectedNssai, (enters plmnSearch).over .gpp, performs plmnSelection]
    ++ ends)
  ++  story 8000 "UE8" (know [isUe, registered .gpp, snpnMode, snpnCell, registeredForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 93))) [sends .gpp ueAccept, deletes rejectedNssai, (enters plmnSearch).over .gpp, performs snpnSelection]
    ++ ends)

def noIabSubject : Subject where
  title := "NAS: the network refuses an IAB-node or ends onboarding, #36 and #93"
  members := [⟨noIabStatus.watch⟩, ⟨noIabSearch.watch⟩, ⟨noIabForbids.watch⟩, ⟨noIabT3245.watch⟩, ⟨noIabNoT3245.watch⟩, ⟨noIabEmm.watch⟩,
    ⟨noIabSearchSnpn.watch⟩, ⟨noIabListPlain.watch⟩, ⟨noIabList.watch⟩, ⟨noIabListLocalized.watch⟩, ⟨noIabListOnboarding.watch⟩, ⟨noIabListWithGins.watch⟩,
    ⟨noIabListLocalizedWithGins.watch⟩, ⟨onboardingEndsPlmn.watch⟩, ⟨onboardingEndsSnpn.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noIabScenario
  together := Or.inr (by decide +kernel)

/-- SNPNs with a credentials holder, for localized services, for onboarding. -/
def noSnpnScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, snpnMode, snpnCell, supportsCredentialsHolder]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 74))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnTemporarilyEntry, stores snpnTemporarilyGin, (enters plmnSearch).over .gpp, performs snpnSelection]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, snpnMode, snpnCell, localizedSnpn, localizedServicesEnabled]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 74))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnTemporarilyLocalized, stores snpnTemporarilyLocalizedGin, (enters plmnSearch).over .gpp, performs snpnSelection]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, snpnMode, snpnCell, registeredForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 74))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnTemporarilyOnboarding, (enters plmnSearch).over .gpp, performs snpnSelectionAny]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, snpnMode, snpnCell, supportsCredentialsHolder, globallyUniqueSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 75))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnPermanently, stores snpnPermanentlyGin, (enters plmnSearch).over .gpp, performs snpnSelection]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, snpnMode, snpnCell, localizedSnpn, localizedServicesEnabled, globallyUniqueSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 75))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnPermanentlyLocalized, stores snpnPermanentlyLocalizedGin, (enters plmnSearch).over .gpp, performs snpnSelection]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, snpnMode, snpnCell, registeredForOnboarding, globallyUniqueSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 75))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnPermanentlyOnboarding, (enters plmnSearch).over .gpp, performs snpnSelectionAny]
    ++ ends)

def noSnpnSubject : Subject where
  title := "NAS: the network refuses the SNPN, #74 and #75"
  members := [⟨snpnForNowStatus.watch⟩, ⟨snpnForNowList.watch⟩, ⟨snpnForNowListLocalized.watch⟩, ⟨snpnForNowListOnboarding.watch⟩, ⟨snpnForNowListWithGins.watch⟩, ⟨snpnForNowListLocalizedWithGins.watch⟩,
    ⟨snpnForNowSearch.watch⟩, ⟨snpnForNowSelection.watch⟩, ⟨snpnForNowSelectionAny.watch⟩, ⟨snpnForGoodStatus.watch⟩, ⟨snpnForGoodList.watch⟩, ⟨snpnForGoodListLocalized.watch⟩,
    ⟨snpnForGoodListOnboarding.watch⟩, ⟨snpnForGoodListWithGins.watch⟩, ⟨snpnForGoodListLocalizedWithGins.watch⟩, ⟨snpnForGoodSearch.watch⟩, ⟨snpnForGoodSelection.watch⟩, ⟨snpnForGoodSelectionAny.watch⟩,
    ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noSnpnScenario
  together := Or.inr (by decide +kernel)

/-- Congestion, N1 mode, non-3GPP access, a wireline access area, UAS services. -/
def noServiceScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration]
    ++ [(.deed, starts t3346)]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 22 ++ tlv 0x5f [33]))) [sends .gpp ueAccept, deletes rejectedNssai, stops t3346, setsUpdateStatus notUpdated, resets registrationCounter, (enters attemptingRegistration).over .gpp, startsAsReceived t3346, setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, singleRegistration]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 27))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, (enters limitedService).over .gpp, disablesN1 .gpp, disablesN1 .non, setsEpsStatus epsRoamingNotAllowed, resets attachCounter, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .non, samePlmnOnBoth, singleRegistration]
    ++ lack [registered .gpp]
    ++ on (receives .non (networkRequest false [.non] (causeIe 72))) [sends .non ueAccept, (enters deregistered).over .non, deletes rejectedNssai, (setsUpdateStatus roamingNotAllowed).over .non, storesUpdateStatus.over .non, (deletes guti5g).over .non, (deletes lastTai).over .non, (deletes taiList).over .non, (deletes ngKsi).over .non, (resets registrationCounter).over .non, disablesN1 .non, (enters plmnSearch).over .gpp, performs plmnSelection] [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, setsEpsStatus epsNotUpdated, setsEpsStatus epsRoamingNotAllowed, resets attachCounter]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .non, wirelineAccess]
    ++ on (receives .non (networkRequest false [.non] (causeIe 77))) [sends .non ueAccept, (enters deregistered).over .non, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, performs wirelineHandling] [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, setsEpsStatus epsNotUpdated, setsEpsStatus epsRoamingNotAllowed, resets attachCounter]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, singleRegistration, supportsUas]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 79))) [sends .gpp ueAccept, (enters normalService).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered]
    ++ on n1Released [sends .gpp (registrationRequest 1 gutiExample)] [includesUavId]
    ++ ends)

def noServiceSubject : Subject where
  title := "NAS: the network refuses a service, #22, #27, #72, #77 and #79"
  members := [⟨congestionStops.watch⟩, ⟨congestionStatus.watch⟩, ⟨congestionEps.watch⟩, ⟨noN1Status.watch⟩, ⟨noN1Disables.watch⟩, ⟨noN1Eps.watch⟩,
    ⟨noNon3gppStatus.watch⟩, ⟨noNon3gppDisables.watch⟩, ⟨noNon3gppSearch.watch⟩, ⟨noWirelineStatus.watch⟩, ⟨noUasStatus.watch⟩, ⟨noUasState.watch⟩,
    ⟨noUasEps.watch⟩, ⟨noUavIdAgain.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noServiceScenario
  together := Or.inr (by decide +kernel)

/-- A UE with other S-NSSAIs, one that waits for room, one whose S-NSSAIs are all rejected, one with default S-NSSAIs only, one refused in its registration area. -/
def noSlicesScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration, hasAllowedNssai, hasConfiguredNssai, someSliceNotRejected]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, (enters normalService).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, performs staysInCell, performs cellReselection, performs registrationWithOtherSlices, setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered] [disablesN1ForPlmn]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, hasAllowedNssai, waitsForRoom]
    ++ lack [hasConfiguredNssai, someSliceNotRejected]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, (enters plmnSearch).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, performs plmnOrSnpnSelection, performs staysInCell, performs useAfterRoom] [disablesN1ForPlmn]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, hasConfiguredNssai, allRejectedForGood]
    ++ lack [hasAllowedNssai, someSliceNotRejected]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, (enters plmnSearch).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, performs plmnOrSnpnSelection, disablesN1ForPlmn]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, someDefaultNotRejected]
    ++ lack [hasAllowedNssai, hasConfiguredNssai]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, (enters normalService).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, performs staysInCell, performs cellReselection, performs registrationWithDefaultSlices]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, allRejectedForGood]
    ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, someRejectedInArea]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, (enters plmnSearch).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, performs plmnOrSnpnSelection, disablesN1ForPlmn]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, someRejectedInArea]
    ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, allRejectedForGood]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, (enters limitedService).over .gpp, performs cellSearchOutsideArea, stores areaTaisRoaming] [disablesN1ForPlmn]
    ++ ends)
  ++  story 7000 "UE7" (know [isUe, registered .gpp, snpnMode, snpnCell, supportsEquivalentSnpns, someRejectedInArea]
    ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, (enters limitedService).over .gpp, performs cellSearchOutsideArea, stores areaTaisRoamingSnpn, stores areaTaisRoamingEntry]
    ++ ends)
  ++  story 8000 "UE8" (know [isUe, registered .gpp, someRejectedInArea]
    ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62 ++ tlv 0x1d [0, 0, 0xf1, 0x10, 0, 0, 1]))) [sends .gpp ueAccept, (enters limitedService).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter] [stores areaTaisRoaming]
    ++ ends)

def noSlicesSubject : Subject where
  title := "NAS: the network has no slice for the UE, #62"
  members := [⟨noSlicesStatus.watch⟩, ⟨noSlicesState.watch⟩, ⟨noSlicesOtherSlices.watch⟩, ⟨noSlicesSelection.watch⟩, ⟨noSlicesDisablesN1.watch⟩, ⟨noSlicesKeepsN1.watch⟩,
    ⟨noSlicesDefaultSlices.watch⟩, ⟨noSlicesArea.watch⟩, ⟨noSlicesAreaTais.watch⟩, ⟨noSlicesAreaTaisLeft.watch⟩, ⟨noSlicesAreaTaisOfSnpn.watch⟩, ⟨noSlicesAreaTaisOfEntry.watch⟩,
    ⟨noSlicesDefaultSelection.watch⟩, ⟨noSlicesDefaultDisablesN1.watch⟩, ⟨noSlicesWaitsForRoom.watch⟩, ⟨noSlicesEps.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noSlicesScenario
  together := Or.inr (by decide +kernel)

/-- From a CAG cell and a non-CAG cell, with and without a new "CAG information list"; the last story is from a CAG cell without one. -/
def noCagScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration, cagCell, inHomePlmn, cellCagAuthorized]
    ++ lack [onlyViaCag]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 76 ++ tlvE 0x75 []))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, updatesCag wholeList, (enters limitedService).over .gpp, performs cellSearchCag, setsEpsStatus epsRoamingNotAllowed, resets attachCounter, entersEmm emmDeregistered] [updatesCag cellIdsDeleted, updatesCag indicationStored]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, cagListHasServingEntry]
    ++ lack [inHomePlmn, cagCell, someCagAuthorized]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 76 ++ tlvE 0x75 []))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, updatesCag servingEntry, (enters plmnSearch).over .gpp, performs plmnSelectionCag] [updatesCag cellIdsDeleted, updatesCag indicationStored]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp]
    ++ lack [inHomePlmn, cagListHasServingEntry, cagCell]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 76 ++ tlvE 0x71 []))) [sends .gpp ueAccept, (enters deregistered).over .gpp, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, updatesCag servingEntryRemoved] [updatesCag cellIdsDeleted, updatesCag indicationStored]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, cagCell, cellCagAuthorized, onlyViaCag]
    ++ lack [someCagAuthorized]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 76))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, updatesCag cellIdsDeleted, (enters plmnSearch).over .gpp, performs plmnSelectionCag]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, someCagAuthorized]
    ++ lack [hasCagEntry, hasCagList]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 76))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, updatesCag indicationStored, updatesCag entryAdded, updatesCag listCreated, (enters limitedService).over .gpp, performs cellSearchCag]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, cagCell, someCagAuthorized]
    ++ lack [hasCagEntry, hasCagList]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 76))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, updatesCag indicationStored, updatesCag entryAdded, updatesCag listCreated, (enters limitedService).over .gpp, performs cellSearchCag]
    ++ ends)

def noCagSubject : Subject where
  title := "NAS: the network refuses the CAG cell, #76"
  members := [⟨noCagStatus.watch⟩, ⟨noCagReplaces.watch⟩, ⟨noCagReplacesEntry.watch⟩, ⟨noCagRemovesEntry.watch⟩, ⟨noCagForgetsCell.watch⟩, ⟨noCagStoresIndication.watch⟩,
    ⟨noCagAddsEntry.watch⟩, ⟨noCagCreatesList.watch⟩, ⟨noCagOnlyReplaces.watch⟩, ⟨noCagCell.watch⟩, ⟨noCagCellPlmn.watch⟩, ⟨noCagNonCag.watch⟩,
    ⟨noCagNonCagPlmn.watch⟩, ⟨noCagEps.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noCagScenario
  together := Or.inr (by decide +kernel)

/-- No cause, an unknown one, and #11 and #15 where they are abnormal. -/
def otherCausesScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration, supportsS1]
    ++ lack [samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp])) [sends .gpp ueAccept, (enters deregistered).over .gpp, deletes rejectedNssai, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns, deletes guti5g, deletes ngKsi, performs eutranSelection, performs plmnSelection, disablesN1 .gpp, setsEpsStatus epsNotUpdated, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, singleRegistration]
    ++ lack [samePlmnOnBoth, supportsS1]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 99))) [sends .gpp ueAccept, deletes rejectedNssai, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns, deletes guti5g, deletes ngKsi, (enters plmnSearch).over .gpp, performs plmnOrSnpnSelection, performs eutranSelection, performs plmnSelection, disablesN1 .gpp, setsEpsStatus epsNotUpdated, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, samePlmnOnBoth, supportsS1, snpnMode, snpnCell]
    ++ lack [singleRegistration]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 11))) [sends .gpp ueAccept, (enters attemptingRegistration).over .gpp, deletes rejectedNssai, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentSnpns] [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, setsEpsStatus epsNotUpdated, setsEpsStatus epsRoamingNotAllowed, resets attachCounter, deletes guti5g, deletes ngKsi]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp]
    ++ lack [supportsS1, singleRegistration]
    ++ on (receives .gpp (networkRequest false [.gpp])) [sends .gpp ueAccept, deletes rejectedNssai, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns, (enters plmnSearch).over .gpp, performs plmnOrSnpnSelection] [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, setsEpsStatus epsNotUpdated, setsEpsStatus epsRoamingNotAllowed, resets attachCounter]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .non]
    ++ lack [singleRegistration]
    ++ on (receives .non (networkRequest false [.non] (causeIe 15))) [sends .non ueAccept, (enters attemptingRegistration).over .non, deletes rejectedNssai, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns] [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, setsEpsStatus epsNotUpdated, setsEpsStatus epsRoamingNotAllowed, resets attachCounter]
    ++ ends)

def otherCausesSubject : Subject where
  title := "NAS: the network gives no 5GMM cause, or an unexpected one"
  members := [⟨leavesEpsAlone.watch⟩, ⟨abnormalStatus.watch⟩, ⟨abnormalPlmns.watch⟩, ⟨abnormalSnpns.watch⟩, ⟨abnormalForgetsIds.watch⟩, ⟨abnormalKeepsIds.watch⟩,
    ⟨abnormalMaySearch.watch⟩, ⟨abnormalAttempts.watch⟩, ⟨abnormalAttemptsOrSearches.watch⟩, ⟨abnormalSingleState.watch⟩, ⟨abnormalSelectsEutran.watch⟩, ⟨abnormalSelectsPlmn.watch⟩,
    ⟨abnormalDisablesN1.watch⟩, ⟨abnormalEps.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := otherCausesScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
