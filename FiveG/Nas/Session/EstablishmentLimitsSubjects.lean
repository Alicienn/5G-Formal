import FiveG.Nas.Session.EstablishmentLimits
import FiveG.Nas.Story

/-! The subjects of EstablishmentLimits.lean: 5GSM: when the UE may not request a PDU session, and the maximum numbers of PDU sessions (24.501 6.4.1.1, 6.4.1.5, 6.4.1.5A). -/
namespace FiveG.Nas

def establishmentLimits1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isUe, dnnInLadn, outsideLadnOfInfo] ++ lack [] ++ on wantsEstablishment [] [initiates establishmentProc, establishmentTransfer] ++ ends)
  ++ story 1100 "Est1r0x1" (know [isUe, dnnInExtended, noSliceForLadn] ++ lack [] ++ on wantsEstablishment [] [initiates establishmentProc, establishmentTransfer] ++ ends)
  ++ story 1200 "Est1r0x2" (know [isUe, dnnInExtended, sliceNotOfLadn] ++ lack [] ++ on wantsEstablishment [] [initiates establishmentProc, establishmentTransfer] ++ ends)
  ++ story 1300 "Est1r0x3" (know [isUe, dnnSliceInExtended, outsideLadnOfExtended] ++ lack [] ++ on wantsEstablishment [] [initiates establishmentProc, establishmentTransfer] ++ ends)
  ++ story 1400 "Est1r1x0" (know [isUe, forTransferTo3gpp, dataOff] ++ lack [dataOffExempt] ++ on wantsEstablishment [] [establishmentTransfer] ++ ends)
  ++ story 1500 "Est1r2x0" (know [isUe, nbN1, prefersUserPlaneCiot, userPlaneCiotAccepted, userPlaneAtMaximum] ++ lack [] ++ on wantsEstablishment [] [initiates establishmentProc, establishmentTransfer] ++ ends)
  ++ story 1600 "Est1r3x0" (know [isUe, movesToNon3gpp, prefersControlPlaneCiot, controlPlaneCiotAccepted, controlPlaneOnly] ++ lack [] ++ on wantsEstablishment [] [establishmentTransfer] ++ ends)
  ++ story 1700 "Est1r4x0" (know [isUe, outsideNsAos] ++ lack [] ++ on wantsEstablishment [] [initiates establishmentProc, establishmentTransfer] ++ ends)
  ++ story 1800 "Est1r4x1" (know [isUe, outsideSliceTas] ++ lack [] ++ on wantsEstablishment [] [initiates establishmentProc, establishmentTransfer] ++ ends)
  ++ story 1900 "Est1r5x0" (know [isUe, atMaxSessions, connectivityAsked] ++ lack [] ++ on wantsEstablishment [] [initiates establishmentProc] ++ ends)
  ++ story 2000 "Est1r6x0" (know [isUe, estEmergencyOne] ++ lack [] ++ on releasesForRoom [] [releasesThisOne] ++ ends)
  ++ story 2100 "Est1r7x0" (know [isUe, forEmergencyRoom, releasesLocallyChosen, maSession] ++ lack [] ++ on releasesForRoom [registersOverEach] ++ ends)
  ++ story 2200 "Est1r7x1" (know [isUe, forEmergencyRoom, releasesLocallyChosen, maSession, estPdnAsResource] ++ lack [] ++ on releasesForRoom [updatesTrackingArea] ++ ends)
  ++ story 2300 "Est1r7x2" (know [isUe, forEmergencyRoom, releasesLocallyChosen] ++ lack [maSession] ++ on releasesForRoom [registersOverItsAccess] ++ ends)
  ++ story 2400 "Est1r8x0" (know [isUe, notForwardedFor maxSessions] ++ lack [] ++ on establishmentNotForwarded [determinesMax plmnScope] ++ ends)
  ++ story 2500 "Est1r8x1" (know [isUe, notForwardedFor snpnMaxSessions] ++ lack [supportsCredentialsHolder, supportsEquivalentSnpns] ++ on establishmentNotForwarded [determinesMax snpnEntryScope] ++ ends)
  ++ story 2600 "Est1r8x2" (know [isUe, notForwardedFor snpnMaxSessions, supportsCredentialsHolder] ++ lack [] ++ on establishmentNotForwarded [determinesMax snpnSelectedScope] ++ ends)
  ++ story 2700 "Est1r8x3" (know [isUe, notForwardedFor snpnMaxSessions, supportsEquivalentSnpns] ++ lack [] ++ on establishmentNotForwarded [determinesMax snpnSelectedScope] ++ ends)
  ++ story 2800 "Est1r9x0" (know [isUe] ++ lack [] ++ on estSwitchedOff [clearsMax allPlmnScope, clearsMax allSnpnScope] ++ ends)
  ++ story 2900 "Est1r10x0" (know [isUe] ++ lack [] ++ on estUsimRemoved [clearsMax allPlmnScope] ++ ends)
  ++ story 3000 "Est1r10x1" (know [isUe, selectedPlmnUsim, supportsCredentialsHolder] ++ lack [] ++ on estUsimRemoved [clearsMax subscriptionSnpnScope] ++ ends)
  ++ story 3100 "Est1r10x2" (know [isUe, selectedPlmnUsim, supportsEquivalentSnpns] ++ lack [] ++ on estUsimRemoved [clearsMax subscriptionSnpnScope] ++ ends)

def establishmentLimits1Subject : Subject where
  title := "5GSM: when the UE may not request a PDU session, and the maximum numbers of PDU sessions, part 1"
  members := [⟨noLadnRequestOutside.watch⟩, ⟨noTransferTo3gppWithDataOff.watch⟩, ⟨noRequestBeyondUserPlane.watch⟩, ⟨noTransferToNon3gppControlPlaneOnly.watch⟩, ⟨noRequestOutsideSliceArea.watch⟩, ⟨noRequestAtMax.watch⟩, ⟨keepsEmergencyWhenReleasing.watch⟩, ⟨tellsAfterLocalReleaseForEmergency.watch⟩, ⟨takesMaxWhenNotForwarded.watch⟩, ⟨clearsMaxAtSwitchOff.watch⟩, ⟨clearsMaxWithUsim.watch⟩]
  scenario := establishmentLimits1Scenario
  together := Or.inr (by decide +kernel)

def establishmentLimits2Scenario : List Event :=
  story 1000 "Est2r0x0" (know [isUe, entryOfCurrentSnpn] ++ lack [supportsCredentialsHolder, supportsEquivalentSnpns] ++ on estEntryUpdated [clearsMax entrySnpnScope] ++ ends)
  ++ story 1100 "Est2r0x1" (know [isUe, selectedEntry, supportsCredentialsHolder] ++ lack [] ++ on estEntryUpdated [clearsMax selectedSnpnScope] ++ ends)
  ++ story 1200 "Est2r0x2" (know [isUe, selectedEntry, supportsEquivalentSnpns] ++ lack [] ++ on estEntryUpdated [clearsMax selectedSnpnScope] ++ ends)
  ++ story 1300 "Est2r1x0" (know [isUe] ++ lack [previousOnBoth] ++ on estNewNetwork [clearsMax anyScope] ++ ends)
  ++ story 1400 "Est2r2x0" (know [isUe, nbN1] ++ lack [exceptionReportingSession] ++ on wantsUserPlaneAtMax [releasesThisOne] ++ ends)
  ++ story 1500 "Est2r3x0" (know [isUe, nbN1, exceptionReportingSession] ++ lack [] ++ on wantsUserPlaneAtMax [] [releasesThisOne] ++ ends)
  ++ story 1600 "Est2r4x0" (know [isUe, nbN1, exceptionReportingAsked] ++ lack [] ++ on wantsUserPlaneAtMax [releasesOne] ++ ends)
  ++ story 1700 "Est2r5x0" (know [isUe, nbN1, forUserPlaneRoom] ++ lack [] ++ on releasesForRoom [releasesBySignalling] ++ ends)
  ++ story 1800 "Est2r6x0" (know [isUe, nbN1, forUserPlaneRoom] ++ lack [] ++ on releasesForRoom [] [releasesLocally] ++ ends)

def establishmentLimits2Subject : Subject where
  title := "5GSM: when the UE may not request a PDU session, and the maximum numbers of PDU sessions, part 2"
  members := [⟨clearsMaxOnEntryUpdate.watch⟩, ⟨mayClearMaxOnNewNetwork.watch⟩, ⟨mayReleaseForUserPlane.watch⟩, ⟨keepsExceptionReportingSession.watch⟩, ⟨releasesForExceptionReporting.watch⟩, ⟨releasesForUserPlaneBySignalling.watch⟩, ⟨noLocalReleaseForUserPlane.watch⟩]
  scenario := establishmentLimits2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
