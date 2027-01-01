import FiveG.Nas.Registration.Applying
import FiveG.Nas.Story

/-! The subjects of: what the UE does with the slicing, steering of roaming, interworking and access information of the REGISTRATION ACCEPT of an initial registration (24.501 5.5.1.2.4) -/
namespace FiveG.Nas

def regApplying0Scenario : List Event :=
  story 1000 "Apply0p0r0c0" (know [isUe, acceptHas "a partially rejected NSSAI"] ++ on takesAcceptSlices [storesPartlyRejected] ++ ends)
  ++ story 1100 "Apply0p0r0c1" (know [isUe, acceptHas "a partially allowed NSSAI"] ++ on takesAcceptSlices [storesPartlyAllowed] ++ ends)
  ++ story 1200 "Apply0p0r0c2" (know [isUe, acceptHas "NSAG information"] ++ on takesAcceptSlices [storesNsagGiven] ++ ends)
  ++ story 1300 "Apply0p0r0c3" (know [isUe, acceptHas "an alternative NSSAI"] ++ on takesAcceptSlices [storesAlternativeGiven] ++ ends)
  ++ story 1400 "Apply0p0r0c4" (know [isUe, acceptHas "an allowed NSSAI"] ++ on takesAcceptSlices [storesAllowedGiven] ++ ends)
  ++ story 1500 "Apply0p0r0c5" (know [isUe, acceptHas "an allowed NSSAI", areaAcrossPlmns] ++ on takesAcceptSlices [storesAllowedGiven, storesAllowedForEach] ++ ends)
  ++ story 1600 "Apply0p0r0c6" (know [isUe, acceptHas "a new configured NSSAI"] ++ on takesAcceptSlices [storesConfiguredGiven] ++ ends)
  ++ story 1700 "Apply0p0r1c0" (know [isUe, acceptHas "a new configured NSSAI", acceptHas "new NSSRG information"] ++ on takesAcceptSlices [storesConfiguredGiven, storesNssrgGiven] ++ ends)
  ++ story 1800 "Apply0p0r1c1" (know [isUe, acceptHas "a new configured NSSAI"] ++ lack [acceptHas "new NSSRG information"] ++ on takesAcceptSlices [storesConfiguredGiven, deletesNssrgStored] ++ ends)
  ++ story 1900 "Apply0p0r1c2" (know [isUe, acceptHas "a new configured NSSAI", acceptHas "new S-NSSAI location validity information"] ++ on takesAcceptSlices [storesConfiguredGiven, storesLocationsGiven] ++ ends)
  ++ story 2000 "Apply0p0r1c3" (know [isUe, acceptHas "a new configured NSSAI"] ++ lack [acceptHas "new S-NSSAI location validity information"] ++ on takesAcceptSlices [storesConfiguredGiven, deletesLocationsStored] ++ ends)
  ++ story 2100 "Apply0p0r1c4" (know [isUe, acceptHas "a new configured NSSAI", acceptHas "new S-NSSAI time validity information"] ++ on takesAcceptSlices [storesConfiguredGiven, storesTimesGiven] ++ ends)
  ++ story 2200 "Apply0p0r1c5" (know [isUe, acceptHas "a new configured NSSAI"] ++ lack [acceptHas "new S-NSSAI time validity information"] ++ on takesAcceptSlices [storesConfiguredGiven, deletesTimesStored] ++ ends)
  ++ story 2300 "Apply0p0r1c6" (know [isUe, acceptHas "a new configured NSSAI", acceptHas "an on-demand NSSAI"] ++ on takesAcceptSlices [storesConfiguredGiven, storesOnDemandGiven] ++ ends)
  ++ story 2400 "Apply0p0r1c7" (know [isUe, acceptHas "a new configured NSSAI"] ++ lack [acceptHas "an on-demand NSSAI"] ++ on takesAcceptSlices [storesConfiguredGiven, deletesOnDemandStored] ++ ends)
  ++ story 2500 "Apply0p0r1c8" (know [isUe, runsInactivityOfDeleted] ++ on takesAcceptSlices [stopsSliceInactivityHere] ++ ends)
  ++ story 2600 "Apply0p0r2c0" (know [isUe, acceptHas "the network slicing subscription change"] ++ on takesAcceptSlices [deletesSlicesElsewhere, removesAreasOfRejected] ++ ends)
  ++ story 2700 "Apply0p0r3c0" (know [isUe, acceptHas "the NSSAA to be performed indicator", acceptHas "a pending NSSAI"] ++ lack [acceptHas "an allowed NSSAI", acceptHas "a partially allowed NSSAI"] ++ on takesAcceptSlices [deletesAllowedStored] ++ ends)
  ++ story 2800 "Apply0p0r3c1" (know [isUe, forUpdate, acceptHas "the NSSAA to be performed indicator", acceptHas "a pending NSSAI"] ++ on takesAcceptSlices [deletesAllowedStored] ++ ends)
  ++ story 2900 "Apply0p0r4c0" (know [isUe] ++ lack [sessionIsEmergency, forUpdate] ++ on waitsForAllowedNssai [] [startsSessionProcedure] ++ ends)
  ++ story 3000 "Apply0p0r4c1" (know [isUe] ++ lack [serviceCaseAllowed, forUpdate] ++ on waitsForAllowedNssai [] [startsServiceRequest] ++ ends)
  ++ story 3100 "Apply0p0r4c2" (know [isUe] ++ lack [transportAllowed, forUpdate] ++ on waitsForAllowedNssai [] [startsNasTransport] ++ ends)
  ++ story 3200 "Apply0p0r5c0" (know [isUe, acceptHas "an NSSAI inclusion mode"] ++ on takesAcceptMode [usesModeGiven] ++ ends)
  ++ story 3300 "Apply0p0r5c1" (know [isUe, modeStored] ++ lack [acceptHas "an NSSAI inclusion mode"] ++ on takesAcceptMode [usesModeStored] ++ ends)
  ++ story 3400 "Apply0p0r5c2" (know [isUe, over .gpp] ++ lack [acceptHas "an NSSAI inclusion mode", modeStored] ++ on takesAcceptMode [usesModeD] ++ ends)
  ++ story 3500 "Apply0p0r5c3" (know [isUe, overUntrusted] ++ lack [acceptHas "an NSSAI inclusion mode", modeStored, forUpdate] ++ on takesAcceptMode [usesModeB] ++ ends)
  ++ story 3600 "Apply0p0r5c4" (know [isUe, overTrusted] ++ lack [acceptHas "an NSSAI inclusion mode", modeStored] ++ on takesAcceptMode [usesModeD] ++ ends)
  ++ story 3700 "Apply0p0r5c5" (know [isUe, forUpdate, overUntrusted] ++ lack [acceptHas "an NSSAI inclusion mode", modeStored] ++ on takesAcceptMode [usesModeC] ++ ends)
  ++ story 3800 "Apply0p0r6c0" (know [isUe, registersOverWireline] ++ lack [acceptHas "an NSSAI inclusion mode", modeStored] ++ on takesAcceptMode [usesModeB] ++ ends)
  ++ story 3900 "Apply0p0r7c0" (know [isUe, acceptHas "operator-defined access category definitions"] ++ on takesAcceptCategories [deletesDefinitions] ++ ends)
  ++ story 4000 "Apply0p0r7c1" (know [isUe, acceptHas "operator-defined access category definitions", definitionsNotEmpty] ++ on takesAcceptCategories [deletesDefinitions, storesDefinitions] ++ ends)
  ++ story 4100 "Apply0p0r8c0" (know [isUe] ++ lack [acceptHas "operator-defined access category definitions"] ++ on takesAcceptCategories [] [deletesDefinitions] ++ ends)

def regApplying0Subject : Subject where
  title := "Slicing information that the UE takes from the acceptance of an initial registration"
  members := [⟨storesSlicesGiven.watch⟩, ⟨takesWithConfigured.watch⟩, ⟨takesSubscriptionNews.watch⟩, ⟨dropsAllowedForNssaa.watch⟩, ⟨waitsForSlices.watch⟩, ⟨settlesInclusionMode.watch⟩, ⟨settlesWirelineMode.watch⟩, ⟨settlesCategories.watch⟩, ⟨keepsCategories.watch⟩]
  scenario := regApplying0Scenario
  together := Or.inr (by decide +kernel)

def regApplying1Scenario : List Event :=
  story 1000 "Apply1p0r0c0" (know [isUe, supportsS1, acceptHas "interworking without N26 not supported"] ++ on takesAcceptInterworking [worksSingle] ++ ends)
  ++ story 1100 "Apply1p0r0c1" (know [isUe, supportsS1, acceptHas "interworking without N26 supported"] ++ lack [dualCapable] ++ on takesAcceptInterworking [worksSingle] ++ ends)
  ++ story 1200 "Apply1p0r0c2" (know [isUe, acceptHas "interworking without N26 not supported"] ++ on takesAcceptInterworking [storesInterworking] ++ ends)
  ++ story 1300 "Apply1p0r0c3" (know [isUe, acceptHas "interworking without N26 supported"] ++ on takesAcceptInterworking [storesInterworking] ++ ends)
  ++ story 1400 "Apply1p0r1c0" (know [isUe, supportsS1, acceptHas "interworking without N26 supported", dualCapable] ++ on takesAcceptInterworking [worksDual] ++ ends)
  ++ story 1500 "Apply1p0r2c0" (know [isUe, canImsVoice] ++ on takesAcceptInterworking [tellsImsAndEmergency] ++ ends)
  ++ story 1600 "Apply1p0r2c1" (know [isUe, canLcs] ++ on takesAcceptInterworking [tellsLcs] ++ ends)
  ++ story 1700 "Apply1p0r2c2" (know [isUe, canAtsss] ++ on takesAcceptInterworking [tellsAtsss] ++ ends)
  ++ story 1800 "Apply1p0r2c3" (know [isUe, supportsPathSwitching] ++ on takesAcceptInterworking [tellsPathSwitching] ++ ends)
  ++ story 1900 "Apply1p0r2c4" (know [isUe, acceptHas "ATSSS not supported", hasMaSession] ++ on takesAcceptInterworking [releasesMaLocally] ++ ends)
  ++ story 2000 "Apply1p0r3c0" (know [isUe, acceptHas "non-3GPP access path switching not supported"] ++ on takesAcceptInterworking [] [switchesPath] ++ ends)

def regApplying1Subject : Subject where
  title := "Interworking and features that the UE takes from the acceptance of an initial registration"
  members := [⟨choosesRegistrationMode.watch⟩, ⟨mayWorkDual.watch⟩, ⟨tellsUpperLayersAtAccept.watch⟩, ⟨noPathSwitching.watch⟩]
  scenario := regApplying1Scenario
  together := Or.inr (by decide +kernel)

def regApplying2Scenario : List Event :=
  story 1000 "Apply2p0r0c0" (know [isUe, expectsSor, acceptHas "a SOR transparent container", triesOtherPlmn] ++ lack [forUpdate, sorPassesIntegrity] ++ on takesAcceptSteering [releasesAfterComplete] ++ ends)
  ++ story 1100 "Apply2p0r0c1" (know [isUe, expectsSor, triesOtherPlmn] ++ lack [forUpdate, acceptHas "a SOR transparent container"] ++ on takesAcceptSteering [releasesWithoutComplete] ++ ends)
  ++ story 1200 "Apply2p0r0c2" (know [isUe, expectsSorInSnpn, acceptHas "a SOR transparent container", triesOtherSnpn] ++ lack [forUpdate, sorPassesIntegrity] ++ on takesAcceptSteering [releasesAfterComplete] ++ ends)
  ++ story 1300 "Apply2p0r0c3" (know [isUe, expectsSorInSnpn, triesOtherSnpn] ++ lack [forUpdate, acceptHas "a SOR transparent container"] ++ on takesAcceptSteering [releasesWithoutComplete] ++ ends)
  ++ story 1400 "Apply2p0r1c0" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter] ++ lack [forUpdate] ++ on takesAcceptSteering [storesSorCounterHere, followsSteering, sendsCompleteForSor] ++ ends)
  ++ story 1500 "Apply2p0r1c1" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter, sorAsksAck] ++ lack [forUpdate] ++ on takesAcceptSteering [includesSorAck, saysCmciSupported] ++ ends)
  ++ story 1600 "Apply2p0r1c2" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter, sorAsksAck, canLocalizedSnpn] ++ lack [forUpdate] ++ on takesAcceptSteering [saysSnpnLsSupported] ++ ends)
  ++ story 1700 "Apply2p0r2c0" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter, over .gpp, triesOtherPlmn] ++ lack [forUpdate] ++ on takesAcceptSteering [releasesAfterComplete] ++ ends)
  ++ story 1800 "Apply2p0r2c1" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter, over .gpp, triesOtherSnpn] ++ lack [forUpdate] ++ on takesAcceptSteering [releasesAfterComplete] ++ ends)
  ++ story 1900 "Apply2p0r2c2" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter, sorAsksAck, supportsCredentialsHolder] ++ lack [forUpdate, snpnMode] ++ on takesAcceptSteering [saysSnpnSiSupported] ++ ends)
  ++ story 2000 "Apply2p0r3c0" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter] ++ lack [forUpdate, over .gpp] ++ on takesAcceptSteering [] [releasesAfterComplete, releasesWithoutComplete] ++ ends)
  ++ story 2100 "Apply2p0r3c1" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter] ++ lack [forUpdate, triesOtherPlmn, triesOtherSnpn] ++ on takesAcceptSteering [] [releasesAfterComplete, releasesWithoutComplete] ++ ends)
  ++ story 2200 "Apply2p0r4c0" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity] ++ lack [forUpdate] ++ on takesAcceptSteering [followsSteering] ++ ends)
  ++ story 2300 "Apply2p0r4c1" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorPreferredList] ++ lack [forUpdate] ++ on takesAcceptSteering [replacesPreferred] ++ ends)
  ++ story 2400 "Apply2p0r4c2" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorSecuredPacket] ++ lack [forUpdate] ++ on takesAcceptSteering [actsAsSmsReceived] ++ ends)
  ++ story 2500 "Apply2p0r4c3" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorNoChange, snpnMode, sorHasSnpnInfo] ++ lack [forUpdate] ++ on takesAcceptSteering [replacesSnpnSi] ++ ends)
  ++ story 2600 "Apply2p0r4c4" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorNoChange, snpnMode, sorHasSnpnInfo, sorHasSnpnLs] ++ lack [forUpdate] ++ on takesAcceptSteering [replacesSnpnSiLs] ++ ends)
  ++ story 2700 "Apply2p0r4c5" (know [isUe, acceptHas "a SOR transparent container", sorPassesIntegrity, sorStoresCmci] ++ lack [forUpdate] ++ on takesAcceptSteering [settlesCmci] ++ ends)
  ++ story 2800 "Apply2p0r5c0" (know [isUe, acceptHas "a SOR transparent container"] ++ lack [forUpdate, sorPassesIntegrity] ++ on takesAcceptSteering [discardsSor] ++ ends)

def regApplying2Subject : Subject where
  title := "Steering of roaming in the acceptance of an initial registration"
  members := [⟨releasesForSteering.watch⟩, ⟨takesSteering.watch⟩, ⟨mayReleaseForSteering.watch⟩, ⟨keepsConnectionAfterSor.watch⟩, ⟨appliesSteering.watch⟩, ⟨discardsBadSteering.watch⟩]
  scenario := regApplying2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
