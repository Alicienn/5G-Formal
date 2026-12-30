import FiveG.Nas.Story
import FiveG.Nas.Registration.Rejection
import FiveG.Nas.Illegal
import FiveG.Nas.PlaceNotAllowed
import FiveG.Nas.SnpnNotAllowed
import FiveG.Nas.ServiceNotAllowed
import FiveG.Nas.CagNotAllowed
import FiveG.Nas.UeCompletion
import FiveG.Nas.ServiceReject

/-! The rules about a SERVICE REJECT and a DEREGISTRATION REQUEST that a REGISTRATION REJECT has to follow too (24.501 5.5.1.2.5), at work after this message. -/
namespace FiveG.Nas

def rejectedIllegalScenario : List Event :=
  story 1000 "RejIll0s0" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [3]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 1100 "RejIll0s1" (know [isUe] ++ lack [forUpdate, snpnMode] ++ on (registrationRejected [3]) [invalidates usimFor5gs] ++ ends)
  ++ story 1200 "RejIll0s2" (know [isUe, snpnMode] ++ lack [forUpdate, registeringForOnboarding, supportsCredentialsHolder, supportsEquivalentSnpns] ++ on (registrationRejected [3]) [invalidates subscriberEntry] ++ ends)
  ++ story 1300 "RejIll0s3" (know [isUe, snpnMode, supportsCredentialsHolder] ++ lack [forUpdate] ++ on (registrationRejected [3]) [invalidates subscriberEntryFor3gpp] ++ ends)
  ++ story 1400 "RejIll0s4" (know [isUe, snpnMode, akaInSnpn] ++ lack [forUpdate] ++ on (registrationRejected [3]) [invalidates usimForSnpn] ++ ends)
  ++ story 1500 "RejIll0s5" (know [isUe] ++ lack [forUpdate, registeringForOnboarding, snpnMode] ++ on (registrationRejected [3]) [deletes equivalentPlmns] ++ ends)
  ++ story 1600 "RejIll0s6" (know [isUe, snpnMode] ++ lack [forUpdate, registeringForOnboarding] ++ on (registrationRejected [3]) [deletes equivalentSnpns] ++ ends)
  ++ story 1700 "RejIll0s7" (know [isUe] ++ lack [forUpdate, registeringForOnboarding] ++ on (registrationRejected [3]) [enters noSupi] ++ ends)
  ++ story 1800 "RejIll0s8" (know [isUe, singleRegistration, over .gpp] ++ lack [forUpdate] ++ on (registrationRejected [3]) [invalidates usimForNonEps] ++ ends)
  ++ story 1900 "RejIll0s9" (know [isUe, registeringForOnboarding] ++ lack [forUpdate] ++ on (registrationRejected [3]) [resets registrationCounter] ++ ends)
  ++ story 2000 "RejIll0s10" (know [isUe, supportsOtherAccess, integrityProtected] ++ lack [forUpdate] ++ on (registrationRejected [3]) [performs otherAccessLikewise] ++ ends)
  ++ story 2100 "RejIll0s11" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [7]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 2200 "RejIll0s12" (know [isUe] ++ lack [forUpdate, snpnMode] ++ on (registrationRejected [7]) [invalidates usimFor5gs] ++ ends)
  ++ story 2300 "RejIll0s13" (know [isUe, snpnMode] ++ lack [forUpdate, registeringForOnboarding, supportsCredentialsHolder, supportsEquivalentSnpns] ++ on (registrationRejected [7]) [invalidates subscriberEntry] ++ ends)
  ++ story 2400 "RejIll0s14" (know [isUe, snpnMode, supportsCredentialsHolder] ++ lack [forUpdate, registeringForOnboarding] ++ on (registrationRejected [7]) [invalidates subscriberEntryFor3gpp] ++ ends)
  ++ story 2500 "RejIll0s15" (know [isUe, snpnMode, akaInSnpn] ++ lack [forUpdate] ++ on (registrationRejected [7]) [invalidates usimForSnpn] ++ ends)
  ++ story 2600 "RejIll0s16" (know [isUe] ++ lack [forUpdate, registeringForOnboarding] ++ on (registrationRejected [7]) [enters noSupi] ++ ends)
  ++ story 2700 "RejIll0s17" (know [isUe, registeringForOnboarding] ++ lack [forUpdate] ++ on (registrationRejected [7]) [resets registrationCounter] ++ ends)
  ++ story 2800 "RejIll0s18" (know [isUe, supportsOtherAccess, integrityProtected] ++ lack [forUpdate] ++ on (registrationRejected [7]) [performs otherAccessLikewise] ++ ends)

def rejectedIllegalSubject : Subject where
  title := "A REGISTRATION REJECT for an illegal UE or ME, and 5GS services not allowed"
  members := [⟨illegalStatus.watch⟩, ⟨illegalUsim.watch⟩, ⟨illegalEntry.watch⟩, ⟨illegalEntryFor3gpp.watch⟩, ⟨illegalUsimInSnpn.watch⟩, ⟨illegalPlmns.watch⟩, ⟨illegalSnpns.watch⟩, ⟨illegalNoSupi.watch⟩, ⟨illegalNonEps.watch⟩, ⟨illegalOnboarding.watch⟩, ⟨illegalOtherAccess.watch⟩, ⟨noServicesStatus.watch⟩, ⟨noServicesUsim.watch⟩, ⟨noServicesEntry.watch⟩, ⟨noServicesEntryFor3gpp.watch⟩, ⟨noServicesUsimInSnpn.watch⟩, ⟨noServicesNoSupi.watch⟩, ⟨noServicesOnboarding.watch⟩, ⟨noServicesOtherAccess.watch⟩]
  scenario := rejectedIllegalScenario
  together := Or.inr (by decide +kernel)

def rejectedPlaceNotAllowed0Scenario : List Event :=
  story 1000 "RejPla0s0" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [11]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 1100 "RejPla0s1" (know [isUe, over .gpp] ++ lack [forUpdate] ++ on (registrationRejected [11]) [(enters plmnSearch).over .gpp] ++ ends)
  ++ story 1200 "RejPla0s2" (know [isUe, over .non] ++ lack [forUpdate] ++ on (registrationRejected [11]) [(enters limitedService).over .non] ++ ends)
  ++ story 1300 "RejPla0s3" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [11]) [stores plmnForbidden] ++ ends)
  ++ story 1400 "RejPla0s4" (know [isUe, usesT3245] ++ lack [forUpdate] ++ on (registrationRejected [11]) [starts t3245] ++ ends)
  ++ story 1500 "RejPla0s5" (know [isUe] ++ lack [forUpdate, usesT3245] ++ on (registrationRejected [11]) [] [starts t3245] ++ ends)
  ++ story 1600 "RejPla0s6" (know [isUe, supportsOtherAccessToSamePlmn, integrityProtected] ++ lack [forUpdate] ++ on (registrationRejected [11]) [performs otherAccessLikewise] ++ ends)
  ++ story 1700 "RejPla0s7" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [12]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 1800 "RejPla0s8" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [12]) [deletes lastTai] ++ ends)
  ++ story 1900 "RejPla0s9" (know [isUe] ++ lack [forUpdate, samePlmnOnBoth] ++ on (registrationRejected [12]) [deletes guti5g] ++ ends)
  ++ story 2000 "RejPla0s10" (know [isUe, samePlmnOnBoth] ++ lack [forUpdate] ++ on (registrationRejected [12]) [] [deletes guti5g] ++ ends)
  ++ story 2100 "RejPla0s11" (know [isUe] ++ lack [forUpdate, snpnMode, carries 0x1e] ++ on (registrationRejected [12]) [stores currentTaiRegional] ++ ends)
  ++ story 2200 "RejPla0s12" (know [isUe, snpnMode] ++ lack [forUpdate] ++ on (registrationRejected [12]) [] [stores currentTaiRegional] ++ ends)
  ++ story 2300 "RejPla0s13" (know [isUe, snpnMode] ++ lack [forUpdate] ++ on (registrationRejected [12]) [stores currentTaiRegionalSnpn] ++ ends)
  ++ story 2400 "RejPla0s14" (know [isUe, localizedSnpn] ++ lack [forUpdate] ++ on (registrationRejected [12]) [stores currentTaiRegionalGin] ++ ends)
  ++ story 2500 "RejPla0s15" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [13]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 2600 "RejPla0s16" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [13]) [deletes lastTai] ++ ends)
  ++ story 2700 "RejPla0s17" (know [isUe] ++ lack [forUpdate, samePlmnOnBoth] ++ on (registrationRejected [13]) [deletes guti5g] ++ ends)
  ++ story 2800 "RejPla0s18" (know [isUe, samePlmnOnBoth] ++ lack [forUpdate] ++ on (registrationRejected [13]) [] [deletes guti5g] ++ ends)
  ++ story 2900 "RejPla0s19" (know [isUe] ++ lack [forUpdate, samePlmnOnBoth, snpnMode] ++ on (registrationRejected [13]) [deletes equivalentPlmns] ++ ends)
  ++ story 3000 "RejPla0s20" (know [isUe, snpnMode] ++ lack [forUpdate, samePlmnOnBoth] ++ on (registrationRejected [13]) [deletes equivalentSnpns] ++ ends)
  ++ story 3100 "RejPla0s21" (know [isUe, samePlmnOnBoth] ++ lack [forUpdate] ++ on (registrationRejected [13]) [] [deletes equivalentPlmns] ++ ends)
  ++ story 3200 "RejPla0s22" (know [isUe] ++ lack [forUpdate, snpnMode, carries 0x1d] ++ on (registrationRejected [13]) [stores currentTaiRoaming] ++ ends)
  ++ story 3300 "RejPla0s23" (know [isUe, snpnMode] ++ lack [forUpdate] ++ on (registrationRejected [13]) [] [stores currentTaiRoaming] ++ ends)

def rejectedPlaceNotAllowed0Subject : Subject where
  title := "A REGISTRATION REJECT for a place, a PLMN or an area not allowed, part 1"
  members := [⟨noPlmnStatus.watch⟩, ⟨noPlmnSearch.watch⟩, ⟨noPlmnSearchNon3gpp.watch⟩, ⟨noPlmnForbids.watch⟩, ⟨noPlmnT3245.watch⟩, ⟨noPlmnNoT3245.watch⟩, ⟨noPlmnOtherAccess.watch⟩, ⟨noAreaStatus.watch⟩, ⟨noAreaForgetsArea.watch⟩, ⟨noAreaForgetsIds.watch⟩, ⟨noAreaKeepsIds.watch⟩, ⟨noAreaStoresTai.watch⟩, ⟨noAreaLeavesTai.watch⟩, ⟨noAreaStoresTaiOfSnpn.watch⟩, ⟨noAreaStoresTaiWithGins.watch⟩, ⟨noRoamingStatus.watch⟩, ⟨noRoamingForgetsArea.watch⟩, ⟨noRoamingForgetsIds.watch⟩, ⟨noRoamingKeepsIds.watch⟩, ⟨noRoamingForgetsPlmns.watch⟩, ⟨noRoamingForgetsSnpns.watch⟩, ⟨noRoamingKeepsPlmns.watch⟩, ⟨noRoamingStoresTai.watch⟩, ⟨noRoamingLeavesTai.watch⟩]
  scenario := rejectedPlaceNotAllowed0Scenario
  together := Or.inr (by decide +kernel)

def rejectedPlaceNotAllowed1Scenario : List Event :=
  story 1000 "RejPla1s0" (know [isUe, snpnMode] ++ lack [forUpdate] ++ on (registrationRejected [13]) [stores currentTaiRoamingSnpn] ++ ends)
  ++ story 1100 "RejPla1s1" (know [isUe, localizedSnpn] ++ lack [forUpdate] ++ on (registrationRejected [13]) [stores currentTaiRoamingGin] ++ ends)
  ++ story 1200 "RejPla1s2" (know [isUe, over .gpp] ++ lack [forUpdate] ++ on (registrationRejected [15]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 1300 "RejPla1s3" (know [isUe, over .gpp] ++ lack [forUpdate] ++ on (registrationRejected [15]) [deletes lastTai] ++ ends)
  ++ story 1400 "RejPla1s4" (know [isUe, over .gpp] ++ lack [forUpdate, samePlmnOnBoth] ++ on (registrationRejected [15]) [deletes guti5g] ++ ends)
  ++ story 1500 "RejPla1s5" (know [isUe, over .gpp, samePlmnOnBoth] ++ lack [forUpdate] ++ on (registrationRejected [15]) [] [deletes guti5g] ++ ends)
  ++ story 1600 "RejPla1s6" (know [isUe, over .gpp, snpnMode] ++ lack [forUpdate] ++ on (registrationRejected [15]) [stores currentTaiRoamingSnpn] ++ ends)
  ++ story 1700 "RejPla1s7" (know [isUe, over .gpp, localizedSnpn] ++ lack [forUpdate] ++ on (registrationRejected [15]) [stores currentTaiRoamingGin] ++ ends)
  ++ story 1800 "RejPla1s8" (know [isUe, over .gpp, carries 0x63, integrityProtected] ++ lack [forUpdate] ++ on (registrationRejected [15]) [stores utilizationWithPlmn] ++ ends)
  ++ story 1900 "RejPla1s9" (know [isUe, satelliteFeatures] ++ lack [forUpdate] ++ on (registrationRejected [78]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 2000 "RejPla1s10" (know [isUe, satelliteFeatures] ++ lack [forUpdate] ++ on (registrationRejected [78]) [deletes lastTai] ++ ends)
  ++ story 2100 "RejPla1s11" (know [isUe, satelliteFeatures] ++ lack [forUpdate, samePlmnOnBoth] ++ on (registrationRejected [78]) [deletes guti5g] ++ ends)
  ++ story 2200 "RejPla1s12" (know [isUe, satelliteFeatures, samePlmnOnBoth] ++ lack [forUpdate] ++ on (registrationRejected [78]) [] [deletes guti5g] ++ ends)
  ++ story 2300 "RejPla1s13" (know [isUe, satelliteFeatures] ++ lack [forUpdate, samePlmnOnBoth] ++ on (registrationRejected [78]) [deletes equivalentPlmns] ++ ends)
  ++ story 2400 "RejPla1s14" (know [isUe, satelliteFeatures, samePlmnOnBoth] ++ lack [forUpdate] ++ on (registrationRejected [78]) [] [deletes equivalentPlmns] ++ ends)
  ++ story 2500 "RejPla1s15" (know [isUe, satelliteFeatures, satelliteAccess] ++ lack [forUpdate] ++ on (registrationRejected [78]) [stores plmnAtLocation] ++ ends)
  ++ story 2600 "RejPla1s16" (know [isUe, satelliteFeatures] ++ lack [forUpdate, satelliteAccess] ++ on (registrationRejected [78]) [stores lspPlmnAtLocation] ++ ends)
  ++ story 2700 "RejPla1s17" (know [isUe, satelliteFeatures] ++ lack [forUpdate] ++ on (registrationRejected [78]) [starts locationTimer] ++ ends)

def rejectedPlaceNotAllowed1Subject : Subject where
  title := "A REGISTRATION REJECT for a place, a PLMN or an area not allowed, part 2"
  members := [⟨noRoamingStoresTaiOfSnpn.watch⟩, ⟨noRoamingStoresTaiWithGins.watch⟩, ⟨noCellStatus.watch⟩, ⟨noCellForgetsArea.watch⟩, ⟨noCellForgetsIds.watch⟩, ⟨noCellKeepsIds.watch⟩, ⟨noCellStoresTaiOfSnpn.watch⟩, ⟨noCellStoresTaiWithGins.watch⟩, ⟨noCellUtilization.watch⟩, ⟨notHereStatus.watch⟩, ⟨notHereForgetsArea.watch⟩, ⟨notHereForgetsIds.watch⟩, ⟨notHereKeepsIds.watch⟩, ⟨notHereForgetsPlmns.watch⟩, ⟨notHereKeepsPlmns.watch⟩, ⟨notHereSatellite.watch⟩, ⟨notHereTerrestrial.watch⟩, ⟨notHereSearch.watch⟩]
  scenario := rejectedPlaceNotAllowed1Scenario
  together := Or.inr (by decide +kernel)

def rejectedSnpnNotAllowed0Scenario : List Event :=
  story 1000 "RejSnp0s0" (know [isUe, over .gpp, iabNode] ++ lack [forUpdate] ++ on (registrationRejected [36]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 1100 "RejSnp0s1" (know [isUe, over .gpp, iabNode] ++ lack [forUpdate, snpnMode] ++ on (registrationRejected [36]) [deletes equivalentPlmns] ++ ends)
  ++ story 1200 "RejSnp0s2" (know [isUe, over .gpp, iabNode] ++ lack [forUpdate, snpnMode] ++ on (registrationRejected [36]) [stores plmnForbidden] ++ ends)
  ++ story 1300 "RejSnp0s3" (know [isUe, over .gpp, iabNode, usesT3245] ++ lack [forUpdate, snpnMode] ++ on (registrationRejected [36]) [starts t3245] ++ ends)
  ++ story 1400 "RejSnp0s4" (know [isUe, over .gpp, iabNode] ++ lack [forUpdate, snpnMode, usesT3245] ++ on (registrationRejected [36]) [] [starts t3245] ++ ends)
  ++ story 1500 "RejSnp0s5" (know [isUe, over .gpp, iabNode, snpnMode] ++ lack [forUpdate] ++ on (registrationRejected [36]) [enters plmnSearch] ++ ends)
  ++ story 1600 "RejSnp0s6" (know [isUe, over .gpp, iabNode, snpnMode] ++ lack [forUpdate, localizedSnpn, registeringForOnboarding, supportsCredentialsHolder, supportsEquivalentSnpns] ++ on (registrationRejected [36]) [stores snpnTemporarily] ++ ends)
  ++ story 1700 "RejSnp0s7" (know [isUe, over .gpp, iabNode, snpnMode, supportsCredentialsHolder] ++ lack [forUpdate, localizedSnpn, registeringForOnboarding] ++ on (registrationRejected [36]) [stores snpnTemporarilyEntry] ++ ends)
  ++ story 1800 "RejSnp0s8" (know [isUe, over .gpp, iabNode, snpnMode, localizedSnpn] ++ lack [forUpdate, registeringForOnboarding] ++ on (registrationRejected [36]) [stores snpnTemporarilyLocalized] ++ ends)
  ++ story 1900 "RejSnp0s9" (know [isUe, over .gpp, iabNode, snpnMode, registeringForOnboarding] ++ lack [forUpdate] ++ on (registrationRejected [36]) [stores snpnTemporarilyOnboarding] ++ ends)
  ++ story 2000 "RejSnp0s10" (know [isUe, over .gpp, iabNode, snpnMode, supportsCredentialsHolder] ++ lack [forUpdate] ++ on (registrationRejected [36]) [stores snpnTemporarilyGin] ++ ends)
  ++ story 2100 "RejSnp0s11" (know [isUe, over .gpp, iabNode, snpnMode, localizedServicesEnabled, localizedSnpn] ++ lack [forUpdate] ++ on (registrationRejected [36]) [stores snpnTemporarilyLocalizedGin] ++ ends)
  ++ story 2200 "RejSnp0s12" (know [isUe, snpnCell, snpnMode] ++ on (registrationRejected [74]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 2300 "RejSnp0s13" (know [isUe, snpnCell, snpnMode] ++ lack [localizedSnpn, registeringForOnboarding] ++ on (registrationRejected [74]) [stores snpnTemporarilyEntry] ++ ends)
  ++ story 2400 "RejSnp0s14" (know [isUe, snpnCell, snpnMode, localizedSnpn] ++ lack [registeringForOnboarding] ++ on (registrationRejected [74]) [stores snpnTemporarilyLocalized] ++ ends)
  ++ story 2500 "RejSnp0s15" (know [isUe, snpnCell, snpnMode, registeringForOnboarding] ++ on (registrationRejected [74]) [stores snpnTemporarilyOnboarding] ++ ends)
  ++ story 2600 "RejSnp0s16" (know [isUe, snpnCell, snpnMode, supportsCredentialsHolder] ++ on (registrationRejected [74]) [stores snpnTemporarilyGin] ++ ends)
  ++ story 2700 "RejSnp0s17" (know [isUe, snpnCell, snpnMode, localizedServicesEnabled, localizedSnpn] ++ on (registrationRejected [74]) [stores snpnTemporarilyLocalizedGin] ++ ends)
  ++ story 2800 "RejSnp0s18" (know [isUe, snpnCell, snpnMode, registeringForOnboarding] ++ on (registrationRejected [74]) [performs snpnSelectionAny] ++ ends)
  ++ story 2900 "RejSnp0s19" (know [isUe, snpnCell, globallyUniqueSnpn, snpnMode] ++ on (registrationRejected [75]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 3000 "RejSnp0s20" (know [isUe, snpnCell, globallyUniqueSnpn, snpnMode] ++ lack [localizedSnpn, registeringForOnboarding] ++ on (registrationRejected [75]) [stores snpnPermanently] ++ ends)
  ++ story 3100 "RejSnp0s21" (know [isUe, snpnCell, globallyUniqueSnpn, snpnMode, localizedSnpn] ++ lack [registeringForOnboarding] ++ on (registrationRejected [75]) [stores snpnPermanentlyLocalized] ++ ends)
  ++ story 3200 "RejSnp0s22" (know [isUe, snpnCell, globallyUniqueSnpn, snpnMode, registeringForOnboarding] ++ on (registrationRejected [75]) [stores snpnPermanentlyOnboarding] ++ ends)
  ++ story 3300 "RejSnp0s23" (know [isUe, snpnCell, globallyUniqueSnpn, snpnMode, supportsCredentialsHolder] ++ on (registrationRejected [75]) [stores snpnPermanentlyGin] ++ ends)

def rejectedSnpnNotAllowed0Subject : Subject where
  title := "A REGISTRATION REJECT for an SNPN or IAB-node operation not authorized, part 1"
  members := [⟨noIabStatus.watch⟩, ⟨noIabSearch.watch⟩, ⟨noIabForbids.watch⟩, ⟨noIabT3245.watch⟩, ⟨noIabNoT3245.watch⟩, ⟨noIabSearchSnpn.watch⟩, ⟨noIabListPlain.watch⟩, ⟨noIabList.watch⟩, ⟨noIabListLocalized.watch⟩, ⟨noIabListOnboarding.watch⟩, ⟨noIabListWithGins.watch⟩, ⟨noIabListLocalizedWithGins.watch⟩, ⟨snpnForNowStatus.watch⟩, ⟨snpnForNowList.watch⟩, ⟨snpnForNowListLocalized.watch⟩, ⟨snpnForNowListOnboarding.watch⟩, ⟨snpnForNowListWithGins.watch⟩, ⟨snpnForNowListLocalizedWithGins.watch⟩, ⟨snpnForNowSelectionAny.watch⟩, ⟨snpnForGoodStatus.watch⟩, ⟨snpnForGoodList.watch⟩, ⟨snpnForGoodListLocalized.watch⟩, ⟨snpnForGoodListOnboarding.watch⟩, ⟨snpnForGoodListWithGins.watch⟩]
  scenario := rejectedSnpnNotAllowed0Scenario
  together := Or.inr (by decide +kernel)

def rejectedSnpnNotAllowed1Scenario : List Event :=
  story 1000 "RejSnp1s0" (know [isUe, snpnCell, globallyUniqueSnpn, snpnMode, localizedServicesEnabled, localizedSnpn] ++ on (registrationRejected [75]) [stores snpnPermanentlyLocalizedGin] ++ ends)
  ++ story 1100 "RejSnp1s1" (know [isUe, snpnCell, globallyUniqueSnpn, snpnMode, registeringForOnboarding] ++ on (registrationRejected [75]) [performs snpnSelectionAny] ++ ends)

def rejectedSnpnNotAllowed1Subject : Subject where
  title := "A REGISTRATION REJECT for an SNPN or IAB-node operation not authorized, part 2"
  members := [⟨snpnForGoodListLocalizedWithGins.watch⟩, ⟨snpnForGoodSelectionAny.watch⟩]
  scenario := rejectedSnpnNotAllowed1Scenario
  together := Or.inr (by decide +kernel)

def rejectedServiceNotAllowedScenario : List Event :=
  story 1000 "RejSer0s0" (know [isUe, backOffUsable, runs t3346] ++ lack [forUpdate] ++ on (registrationRejected [22]) [stops t3346] ++ ends)
  ++ story 1100 "RejSer0s1" (know [isUe] ++ on (registrationRejected [27]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 1200 "RejSer0s2" (know [isUe, integrityProtected] ++ on (registrationRejected [27]) [disablesN1 .gpp] ++ ends)
  ++ story 1300 "RejSer0s3" (know [isUe, singleRegistration, over .gpp] ++ on (registrationRejected [27]) [setsEpsStatus epsRoamingNotAllowed] ++ ends)
  ++ story 1400 "RejSer0s4" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [62]) [setsUpdateStatus notUpdated] ++ ends)
  ++ story 1500 "RejSer0s5" (know [isUe, hasAllowedNssai, someSliceNotRejected] ++ lack [forUpdate] ++ on (registrationRejected [62]) [performs staysInCell] ++ ends)
  ++ story 1600 "RejSer0s6" (know [isUe, hasAllowedNssai] ++ lack [forUpdate] ++ on (registrationRejected [62]) [] [disablesN1ForPlmn] ++ ends)
  ++ story 1700 "RejSer0s7" (know [isUe, someDefaultNotRejected] ++ lack [forUpdate, hasAllowedNssai, hasConfiguredNssai] ++ on (registrationRejected [62]) [performs staysInCell] ++ ends)
  ++ story 1800 "RejSer0s8" (know [isUe] ++ lack [forUpdate, hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, someRejectedInArea] ++ on (registrationRejected [62]) [performs plmnOrSnpnSelection] ++ ends)
  ++ story 1900 "RejSer0s9" (know [isUe, allRejectedForGood] ++ lack [forUpdate, hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, someRejectedInArea] ++ on (registrationRejected [62]) [disablesN1ForPlmn] ++ ends)
  ++ story 2000 "RejSer0s10" (know [isUe, hasAllowedNssai, waitsForRoom] ++ lack [forUpdate, someSliceNotRejected] ++ on (registrationRejected [62]) [performs staysInCell] ++ ends)
  ++ story 2100 "RejSer0s11" (know [isUe, singleRegistration, over .gpp] ++ lack [forUpdate] ++ on (registrationRejected [62]) [setsEpsStatus epsNotUpdated] ++ ends)
  ++ story 2200 "RejSer0s12" (know [isUe, wirelineAccess] ++ on (registrationRejected [77]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 2300 "RejSer0s13" (know [isUe, supportsUas] ++ lack [forUpdate] ++ on (registrationRejected [79]) [setsUpdateStatus notUpdated] ++ ends)
  ++ story 2400 "RejSer0s14" (know [isUe, supportsUas, singleRegistration, over .gpp] ++ lack [forUpdate] ++ on (registrationRejected [79]) [setsEpsStatus epsNotUpdated] ++ ends)

def rejectedServiceNotAllowedSubject : Subject where
  title := "A REGISTRATION REJECT for N1 mode, slices, wireline access or UAS services not allowed"
  members := [⟨congestionStops.watch⟩, ⟨noN1Status.watch⟩, ⟨noN1Disables.watch⟩, ⟨noN1Eps.watch⟩, ⟨noSlicesStatus.watch⟩, ⟨noSlicesOtherSlices.watch⟩, ⟨noSlicesKeepsN1.watch⟩, ⟨noSlicesDefaultSlices.watch⟩, ⟨noSlicesDefaultSelection.watch⟩, ⟨noSlicesDefaultDisablesN1.watch⟩, ⟨noSlicesWaitsForRoom.watch⟩, ⟨noSlicesEps.watch⟩, ⟨noWirelineStatus.watch⟩, ⟨noUasStatus.watch⟩, ⟨noUasEps.watch⟩]
  scenario := rejectedServiceNotAllowedScenario
  together := Or.inr (by decide +kernel)

def rejectedCagNotAllowedScenario : List Event :=
  story 1000 "RejCag0s0" (know [isUe, over .gpp] ++ on (registrationRejected [76]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 1100 "RejCag0s1" (know [isUe, over .gpp, cagCell, cellCagAuthorized] ++ lack [carries 0x75, carries 0x71] ++ on (registrationRejected [76]) [updatesCag cellIdsDeleted] ++ ends)
  ++ story 1200 "RejCag0s2" (know [isUe, over .gpp] ++ lack [carries 0x75, carries 0x71, cagCell] ++ on (registrationRejected [76]) [updatesCag indicationStored] ++ ends)
  ++ story 1300 "RejCag0s3" (know [isUe, over .gpp] ++ lack [carries 0x75, carries 0x71, cagCell, hasCagEntry] ++ on (registrationRejected [76]) [updatesCag entryAdded] ++ ends)
  ++ story 1400 "RejCag0s4" (know [isUe, over .gpp] ++ lack [carries 0x75, carries 0x71, cagCell, hasCagList] ++ on (registrationRejected [76]) [updatesCag listCreated] ++ ends)
  ++ story 1500 "RejCag0s5" (know [isUe, over .gpp, carries 0x75] ++ on (registrationRejected [76]) [] [updatesCag cellIdsDeleted] ++ ends)
  ++ story 1600 "RejCag0s6" (know [isUe, over .gpp, cagCell] ++ lack [onlyViaCag, carries 0x75, carries 0x71] ++ on (registrationRejected [76]) [enters limitedService] ++ ends)
  ++ story 1700 "RejCag0s7" (know [isUe, over .gpp, cagCell, onlyViaCag] ++ lack [someCagAuthorized, carries 0x75, carries 0x71] ++ on (registrationRejected [76]) [enters plmnSearch] ++ ends)
  ++ story 1800 "RejCag0s8" (know [isUe, over .gpp, someCagAuthorized] ++ lack [cagCell] ++ on (registrationRejected [76]) [enters limitedService] ++ ends)
  ++ story 1900 "RejCag0s9" (know [isUe, over .gpp] ++ lack [cagCell, someCagAuthorized] ++ on (registrationRejected [76]) [enters plmnSearch] ++ ends)
  ++ story 2000 "RejCag0s10" (know [isUe, over .gpp, singleRegistration] ++ on (registrationRejected [76]) [setsEpsStatus epsRoamingNotAllowed] ++ ends)

def rejectedCagNotAllowedSubject : Subject where
  title := "A REGISTRATION REJECT for CAG restrictions"
  members := [⟨noCagStatus.watch⟩, ⟨noCagForgetsCell.watch⟩, ⟨noCagStoresIndication.watch⟩, ⟨noCagAddsEntry.watch⟩, ⟨noCagCreatesList.watch⟩, ⟨noCagOnlyReplaces.watch⟩, ⟨noCagCell.watch⟩, ⟨noCagCellPlmn.watch⟩, ⟨noCagNonCag.watch⟩, ⟨noCagNonCagPlmn.watch⟩, ⟨noCagEps.watch⟩]
  scenario := rejectedCagNotAllowedScenario
  together := Or.inr (by decide +kernel)

def rejectedServiceRejectScenario : List Event :=
  story 1000 "RejSer0s0" (know [isUe, integrityProtected, maintainsCounters] ++ lack [forUpdate, registeringForOnboarding, snpnMode] ++ on (registrationRejected [3]) [setsToMaximum usimCounter] ++ ends)
  ++ story 1100 "RejSer0s1" (know [isUe, singleRegistration, over .gpp, integrityProtected, maintainsCounters] ++ lack [forUpdate] ++ on (registrationRejected [3]) [setsToMaximum nonGprsCounter] ++ ends)
  ++ story 1200 "RejSer0s2" (know [isUe, registeringForOnboarding, integrityProtected] ++ lack [forUpdate] ++ on (registrationRejected [3]) [setsToMaximum snpnCounterAny] ++ ends)
  ++ story 1300 "RejSer0s3" (know [isUe, integrityProtected] ++ on (registrationRejected [73]) [setsToMaximum plmnCounter] ++ ends)
  ++ story 1400 "RejSer0s4" (know [isUe, integrityProtected] ++ lack [snpnMode] ++ on (registrationRejected [27]) [setsToMaximum n1Counter] ++ ends)
  ++ story 1500 "RejSer0s5" (know [isUe, integrityProtected] ++ lack [snpnMode] ++ on (registrationRejected [72]) [setsToMaximum n1CounterNon3gpp] ++ ends)
  ++ story 1600 "RejSer0s6" (know [isUe, integrityProtected, maintainsCounters, iabNode, over .gpp] ++ lack [forUpdate, snpnMode] ++ on (registrationRejected [36]) [setsToMaximum plmnCounter] ++ ends)
  ++ story 1700 "RejSer0s7" (know [isUe, integrityProtected, snpnCell] ++ on (registrationRejected [74]) [setsToMaximum snpnCounter] ++ ends)
  ++ story 1800 "RejSer0s8" (know [isUe] ++ lack [forUpdate, integrityProtected] ++ on (registrationRejected [3]) [] [setsToMaximum usimCounter] ++ ends)
  ++ story 1900 "RejSer0s9" (know [isUe] ++ on (registrationRejected [73]) [setsUpdateStatus roamingNotAllowed] ++ ends)
  ++ story 2000 "RejSer0s10" (know [isUe, over .gpp] ++ on (registrationRejected [73]) [enters plmnSearch] ++ ends)
  ++ story 2100 "RejSer0s11" (know [isUe, over .non] ++ on (registrationRejected [73]) [enters limitedService] ++ ends)
  ++ story 2200 "RejSer0s12" (know [isUe, singleRegistration, over .gpp] ++ on (registrationRejected [73]) [setsEpsStatus epsRoamingNotAllowed] ++ ends)
  ++ story 2300 "RejSer0s13" (know [isUe] ++ lack [forUpdate, integrityProtected, snpnMode, carries 0x1e] ++ on (registrationRejected [12]) [memorizes currentTaiRegional] ++ ends)
  ++ story 2400 "RejSer0s14" (know [isUe, integrityProtected] ++ lack [forUpdate] ++ on (registrationRejected [12]) [] [memorizes currentTaiRegional] ++ ends)
  ++ story 2500 "RejSer0s15" (know [isUe, carries 0x63] ++ lack [forUpdate, integrityProtected] ++ on (registrationRejected [15]) [ignores utilizationIe] ++ ends)
  ++ story 2600 "RejSer0s16" (know [isUe, carries 0x63] ++ lack [forUpdate, integrityProtected] ++ on (registrationRejected [15]) [] [stores utilizationWithPlmn] ++ ends)
  ++ story 2700 "RejSer0s17" (know [isUe, integrityProtected] ++ lack [forUpdate] ++ on (registrationRejected [22]) [startsAsReceived t3346] ++ ends)
  ++ story 2800 "RejSer0s18" (know [isUe] ++ lack [forUpdate, integrityProtected] ++ on (registrationRejected [22]) [startsRandom t3346] ++ ends)
  ++ story 2900 "RejSer0s19" (know [isUe] ++ lack [forUpdate, integrityProtected] ++ on (registrationRejected [22]) [] [startsAsReceived t3346] ++ ends)

def rejectedServiceRejectSubject : Subject where
  title := "A REGISTRATION REJECT for the counters, and what integrity protection changes"
  members := [⟨invalidCounters.watch⟩, ⟨nonEpsCounter.watch⟩, ⟨onboardingCounter.watch⟩, ⟨plmnCounters.watch⟩, ⟨n1Counters.watch⟩, ⟨n1CounterNon3gppOnly.watch⟩, ⟨iabCounter.watch⟩, ⟨snpnCounters.watch⟩, ⟨noCounterUnprotected.watch⟩, ⟨unauthorizedStatus.watch⟩, ⟨unauthorizedSearch.watch⟩, ⟨unauthorizedSearchNon3gpp.watch⟩, ⟨unauthorizedEps.watch⟩, ⟨memorizesTai.watch⟩, ⟨memorizesNoProtected.watch⟩, ⟨ignoresUtilization.watch⟩, ⟨storesNoUnprotectedUtilization.watch⟩, ⟨congestionStartsReceived.watch⟩, ⟨congestionStartsRandom.watch⟩, ⟨noUnprotectedValue.watch⟩]
  scenario := rejectedServiceRejectScenario
  together := Or.inr (by decide +kernel)

def rejectedSlicesScenario : List Event :=
  story 1000 "rejectedSlices0" (know [isUe, rejectedWhy 0] ++ on registrationRejectsSlice [storesRejected forPlmn] ++ ends)
  ++ story 1100 "rejectedSlices1" (know [isUe, rejectedWhy 1] ++ on registrationRejectsSlice [storesRejected forArea] ++ ends)
  ++ story 1200 "rejectedSlices2" (know [isUe, rejectedWhy 2] ++ on registrationRejectsSlice [storesRejected forNssaa] ++ ends)
  ++ story 1300 "rejectedSlices3" (know [isUe, rejectedWhy 3, runs t3526, backOffGiven] ++ lack [backOffZero, backOffDeactivated] ++ on registrationRejectsSlice [storesRejected forMaximum, stops t3526, startsAsReceived t3526] ++ ends)
  ++ story 1400 "rejectedSlices4" (know [isUe, rejectedWhy 3] ++ lack [backOffGiven, backOffZero] ++ on registrationRejectsSlice [storesRejected forMaximum, startsOwnValue t3526] ++ ends)
  ++ story 1500 "rejectedSlices5" (know [isUe, rejectedWhy 3, backOffGiven, backOffZero] ++ on registrationRejectsSlice [] [storesRejected forMaximum, starts t3526] ++ ends)

def rejectedSlicesSubject : Subject where
  title := "A rejected S-NSSAI in a REGISTRATION ACCEPT or REGISTRATION REJECT"
  members := [⟨storesRejectedForPlmn.watch⟩, ⟨storesRejectedForArea.watch⟩, ⟨storesRejectedForNssaa.watch⟩, ⟨storesRejectedForMaximum.watch⟩, ⟨zeroBackOffNotRejected.watch⟩, ⟨stopsT3526.watch⟩, ⟨startsT3526AsReceived.watch⟩, ⟨startsT3526WithOwnValue.watch⟩, ⟨noT3526Otherwise.watch⟩]
  scenario := rejectedSlicesScenario
  together := Or.inr (by decide +kernel)

def forbiddenAreasScenario : List Event :=
  story 1000 "forbiddenAreas0" (know [isUe, satelliteAccess, listedForRoaming, ofOwnPlmns] ++ lack [carries 0x63] ++ on rejectForbidsTai [stores taiForRoaming] ++ ends)
  ++ story 1100 "forbiddenAreas1" (know [isUe, satelliteAccess, listedForRoaming] ++ lack [carries 0x63, ofOwnPlmns] ++ on rejectForbidsTai [ignores theTai] [stores taiForRoaming] ++ ends)
  ++ story 1200 "forbiddenAreas2" (know [isUe, satelliteAccess, listedForRoaming, ofOwnPlmns, carries 0x63] ++ on rejectForbidsTai [] [stores taiForRoaming] ++ ends)
  ++ story 1300 "forbiddenAreas3" (know [isUe, satelliteAccess, listedForRegional, ofOwnPlmns] ++ on rejectForbidsTai [stores taiForRegional] ++ ends)
  ++ story 1400 "forbiddenAreas4" (know [isUe, satelliteAccess, listedForRegional] ++ lack [ofOwnPlmns] ++ on rejectForbidsTai [ignores theTai] [stores taiForRegional] ++ ends)
  ++ story 1500 "forbiddenAreas5" (know [isUe, listedForRoaming, ofOwnPlmns, carries 0x63] ++ on acceptForbidsTai [stores taiForRoaming] ++ ends)
  ++ story 1600 "forbiddenAreas6" (know [isUe, listedForRegional, ofOwnPlmns] ++ on acceptForbidsTai [stores taiForRegional] ++ ends)
  ++ story 1700 "forbiddenAreas7" (know [isUe, listedForRoaming] ++ lack [ofOwnPlmns] ++ on acceptForbidsTai [ignores theTai] [stores taiForRoaming] ++ ends)

def forbiddenAreasSubject : Subject where
  title := "Forbidden tracking areas in a REGISTRATION ACCEPT or REGISTRATION REJECT"
  members := [⟨storesRoaming.watch⟩, ⟨ignoresOtherRoaming.watch⟩, ⟨utilizationInstead.watch⟩, ⟨storesRegional.watch⟩, ⟨ignoresOtherRegional.watch⟩, ⟨ignoresForeignTais.watch⟩]
  scenario := forbiddenAreasScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
