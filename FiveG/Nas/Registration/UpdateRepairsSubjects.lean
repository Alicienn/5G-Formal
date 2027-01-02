import FiveG.Nas.Registration.UpdateRepairs
import FiveG.Nas.Story
import FiveG.Nas.ConfigurationPairs

/-! The subjects of: More demands of the registration for mobility and periodic registration update and of the service request (24.501 5.5.1.3, 5.6.1.2.2) -/
namespace FiveG.Nas

def updateRepairs0Scenario : List Event :=
  story 1000 "updateRepairs0r0c0" (know [isUe, (acceptHas "a list of equivalent PLMNs")] ++ lack [acceptFromSnpn] ++ on updateGivesEquivalents [takesEquivalentPlmns] ++ ends)
  ++ story 1100 "updateRepairs0r0c1" (know [isUe, (acceptHas "a list of equivalent PLMNs")] ++ lack [acceptFromSnpn, hasEmergencySession, registeredForDisasterRoaming] ++ on updateGivesEquivalents [leavesOutForbiddenPlmns] ++ ends)
  ++ story 1200 "updateRepairs0r0c2" (know [isUe] ++ lack [acceptFromSnpn, (acceptHas "a list of equivalent PLMNs")] ++ on updateGivesEquivalents [deletesEquivalentPlmns] ++ ends)
  ++ story 1300 "updateRepairs0r0c3" (know [isUe, acceptFromSnpn, (acceptHas "a list of equivalent SNPNs")] ++ on updateGivesEquivalents [takesEquivalentSnpns] ++ ends)
  ++ story 1400 "updateRepairs0r0c4" (know [isUe, acceptFromSnpn, (acceptHas "a list of equivalent SNPNs")] ++ lack [hasEmergencySession, registeredForOnboarding, localizedSnpn] ++ on updateGivesEquivalents [leavesOutForbiddenSnpns] ++ ends)
  ++ story 1500 "updateRepairs0r0c5" (know [isUe, acceptFromSnpn, localizedSnpn, (acceptHas "a list of equivalent SNPNs")] ++ lack [hasEmergencySession, registeredForOnboarding] ++ on updateGivesEquivalents [leavesOutForbiddenLocalized] ++ ends)
  ++ story 1600 "updateRepairs0r0c6" (know [isUe, acceptFromSnpn] ++ lack [(acceptHas "a list of equivalent SNPNs")] ++ on updateGivesEquivalents [deletesEquivalentSnpns] ++ ends)
  ++ story 1700 "updateRepairs0r1c0" (know [isNetwork, smsfNotReady] ++ on acceptsUpdateAskingSms [saysNoSmsOverNas] ++ ends)
  ++ story 1800 "updateRepairs0r1c1" (know [isNetwork, smsNotAllowedByAmf] ++ on acceptsUpdateAskingSms [saysNoSmsOverNas] ++ ends)
  ++ story 1900 "updateRepairs0r2c0" (know [isNetwork, uePeriodForOwnReasons, uePeriodHasDuration] ++ on updateTellsUnavailability [storesDurationOfUe] ++ ends)
  ++ story 2000 "updateRepairs0r2c1" (know [isNetwork, uePeriodForOwnReasons, uePeriodHasStart] ++ on updateTellsUnavailability [storesStartOfUe] ++ ends)
  ++ story 2100 "updateRepairs0r2c2" (know [isNetwork, uePeriodForCoverage, durationFoundByAmf] ++ on updateTellsUnavailability [storesDurationFound] ++ ends)
  ++ story 2200 "updateRepairs0r2c3" (know [isNetwork, uePeriodForCoverage, startFoundByAmf] ++ on updateTellsUnavailability [storesStartFound] ++ ends)
  ++ story 2300 "updateRepairs0r2c4" (know [isNetwork, uePeriodForOwnReasons] ++ on updateTellsUnavailability [settlesEndReport] ++ ends)
  ++ story 2400 "updateRepairs0r2c5" (know [isNetwork, uePeriodForCoverage] ++ on updateTellsUnavailability [settlesEndReport] ++ ends)
  ++ story 2500 "updateRepairs0r3c0" (know [isUe] ++ on updateSorToAcknowledge [sorAckInComplete, saysCmciSupportedByMe] ++ ends)
  ++ story 2600 "updateRepairs0r3c1" (know [isUe, canLocalizedSnpn] ++ on updateSorToAcknowledge [saysSnpnSiLsSupported] ++ ends)
  ++ story 2700 "updateRepairs0r4c0" (know [isUe, supportsCredentialsHolder] ++ lack [snpnMode] ++ on updateSorToAcknowledge [saysSnpnSiSupportedByMe] ++ ends)
  ++ story 2800 "updateRepairs0r5c0" (know [isNetwork, uuaaDue] ++ lack [uuaaAlreadyGood] ++ on acceptsUpdateWithUavId [startsUuaa, saysUuaaPending, waitsForUuaaAnswer] ++ ends)
  ++ story 2900 "updateRepairs0r6c0" (know [isNetwork, uePutErNssai, allAskedSlicesFull] ++ on answersSlicesOfUpdate [rejectsFullSlices] ++ ends)

def updateRepairs0Subject : Subject where
  title := "More demands of the registration for mobility and periodic registration update and of the service request (24.501 5.5.1.3, 5.6.1.2.2), part 1"
  members := [⟨updateTakesEquivalents.watch⟩, ⟨updateRefusesSms.watch⟩, ⟨updateConfiguresUnavailability.watch⟩, ⟨updateAcknowledgesSor.watch⟩, ⟨updateMayTellSnpnSi.watch⟩, ⟨updateStartsUuaa.watch⟩, ⟨updateHandlesFullSlices.watch⟩]
  scenario := updateRepairs0Scenario
  together := Or.inr (by decide +kernel)

def updateRepairs1Scenario : List Event :=
  story 1000 "updateRepairs1r0c0" (know [isUe, (causeIs 11), snpnCell, snpnMode] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 1100 "updateRepairs1r0c1" (know [isUe, (causeIs 31), snpnCell, snpnMode] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 1200 "updateRepairs1r0c2" (know [isUe, (causeIs 73), snpnCell, snpnMode] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 1300 "updateRepairs1r0c3" (know [isUe, (causeIs 80), snpnCell, snpnMode] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 1400 "updateRepairs1r0c4" (know [isUe, (causeIs 76), snpnCell, snpnMode, withIntegrity] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 1500 "updateRepairs1r0c5" (know [isUe, (causeIs 15), (over .non)] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 1600 "updateRepairs1r0c6" (know [isUe, (causeIs 31), (over .non)] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 1700 "updateRepairs1r0c7" (know [isUe, (causeIs 36), (over .non)] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 1800 "updateRepairs1r0c8" (know [isUe, (causeIs 80), (over .non)] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 1900 "updateRepairs1r0c9" (know [isUe, (causeIs 76), (over .non), withIntegrity] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 2000 "updateRepairs1r0c10" (know [isUe, (causeIs 72), (over .gpp)] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 2100 "updateRepairs1r0c11" (know [isUe, (causeIs 22)] ++ lack [t3346InReject] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 2200 "updateRepairs1r0c12" (know [isUe, (causeIs 74)] ++ lack [snpnCell] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 2300 "updateRepairs1r0c13" (know [isUe, (causeIs 75)] ++ lack [snpnCell] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 2400 "updateRepairs1r0c14" (know [isUe, (causeIs 75)] ++ lack [uniqueSnpnIdentity] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 2500 "updateRepairs1r0c15" (know [isUe, (causeIs 31)] ++ lack [askedCiotAndS1] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 2600 "updateRepairs1r0c16" (know [isUe, (causeIs 36)] ++ lack [iabNode] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 2700 "updateRepairs1r0c17" (know [isUe, (causeIs 77)] ++ lack [registersOverWireline] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 2800 "updateRepairs1r0c18" (know [isUe, (causeIs 77), actsForFnBrg] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 2900 "updateRepairs1r0c19" (know [isUe, (causeIs 78), withIntegrity] ++ lack [satelliteCombination] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 3000 "updateRepairs1r0c20" (know [isUe, (causeIs 79)] ++ lack [(registrationRequestHad "the CAA-level UAV ID")] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 3100 "updateRepairs1r0c21" (know [isUe, (causeIs 80)] ++ lack [disasterUpdate] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 3200 "updateRepairs1r0c22" (know [isUe, (causeIs 81), withIntegrity] ++ lack [usesN3iwf] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 3300 "updateRepairs1r0c23" (know [isUe, (causeIs 81), withIntegrity] ++ lack [(registrationRequestHad "support of slice-based N3IWF selection")] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 3400 "updateRepairs1r0c24" (know [isUe, (causeIs 82), withIntegrity] ++ lack [usesTngf] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 3500 "updateRepairs1r0c25" (know [isUe, (causeIs 82), withIntegrity] ++ lack [(registrationRequestHad "support of slice-based TNGF selection")] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 3600 "updateRepairs1r0c26" (know [isUe, oddUpdateCause] ++ on settlesUpdateReject [takesUpdateRejectAsAbnormal] ++ ends)
  ++ story 3700 "updateRepairs1r1c0" (know [isUe] ++ on fallbackUpdateIsAbnormal [actsAsUpdateAbnormal] ++ ends)
  ++ story 3800 "updateRepairs1r2c0" (know [isUe] ++ lack [zqPartlyRejected] ++ on composesForZq [] [zqRequests] ++ ends)
  ++ story 3900 "updateRepairs1r2c1" (know [isUe, zqPartlyRejected] ++ lack [zqAcceptedHere, zqInsideAos] ++ on composesForZq [] [zqRequests] ++ ends)
  ++ story 4000 "updateRepairs1r2c2" (know [isUe] ++ lack [zqConfigured] ++ on composesForZq [] [zqRequests] ++ ends)
  ++ story 4100 "updateRepairs1r3c0" (know [isUe, zqConfigured, zqPartlyRejected, zqInsideAos] ++ lack [zqAcceptedHere] ++ on composesForZq [zqRequests] ++ ends)
  ++ story 4200 "updateRepairs1r4c0" (know [isUe, sessionWithActiveMulticast] ++ lack [outsideLadn, outsideNsAos, outsideSliceTas] ++ on fillsUplinkInControlPlane [marksThisSession] ++ ends)
  ++ story 4300 "updateRepairs1r4c1" (know [isUe, sessionWithPendingUplink] ++ lack [outsideLadn, outsideNsAos, outsideSliceTas] ++ on fillsUplinkInControlPlane [marksThisSession] ++ ends)

def updateRepairs1Subject : Subject where
  title := "More demands of the registration for mobility and periodic registration update and of the service request (24.501 5.5.1.3, 5.6.1.2.2), part 2"
  members := [⟨updateRejectIsAbnormal.watch⟩, ⟨fallbackUpdateFollowsAbnormal.watch⟩, ⟨zqOnlyAcceptedHere.watch⟩, ⟨zqMayInsideAos.watch⟩, ⟨multicastInUplinkStatus.watch⟩]
  scenario := updateRepairs1Scenario
  together := Or.inr (by decide +kernel)

def updateRepairs2Scenario : List Event :=
  story 1000 "updateRepairs2r0c0" (know [isUe] ++ lack [requestForEmergencySession] ++ on serviceRejectedCongested [campsAsBefore] ++ ends)

def updateRepairs2Subject : Subject where
  title := "More demands of the registration for mobility and periodic registration update and of the service request (24.501 5.5.1.3, 5.6.1.2.2), part 3"
  members := [⟨congestedStaysInCell.watch⟩]
  scenario := updateRepairs2Scenario
  together := Or.inr (by decide +kernel)

theorem updateAcknowledgesSor_or_updateMayTellSnpnSi : Apart updateAcknowledgesSor updateMayTellSnpnSi := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem zqOnlyAcceptedHere_or_zqMayInsideAos : Apart zqOnlyAcceptedHere zqMayInsideAos := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
