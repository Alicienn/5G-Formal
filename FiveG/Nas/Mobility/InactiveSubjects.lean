import FiveG.Nas.Mobility.Inactive
import FiveG.Nas.Story

/-! The subjects of 5GMM-CONNECTED mode with RRC inactive indication, and the suspend and resume of the N1 NAS signalling connection (24.501 5.3.1.4, 5.3.1.5). -/
namespace FiveG.Nas

def mmInactive0Scenario : List Event :=
  story 1000 "I0r0c0u" (know [isUe, connected .gpp, nbN1] ++ on rrcSuspended [] [entersInactive] ++ ends)
  ++ story 1100 "I0r1c0u" (know [isUe, connected .gpp] ++ lack [nbN1, rrcInactive] ++ on rrcSuspended [entersInactive] ++ ends)
  ++ story 1200 "I0r2c0u" (know [isUe, connected .gpp, eCallOnlyMode, ecallConnection] ++ lack [nbN1, rrcInactive] ++ on rrcSuspended [stops t3444, resets t3444, starts t3444] ++ ends)
  ++ story 1300 "I0r2c1u" (know [isUe, connected .gpp, eCallOnlyMode, testCallConnection] ++ lack [nbN1, rrcInactive] ++ on rrcSuspended [stops t3445, resets t3445, starts t3445] ++ ends)
  ++ story 1400 "I0r3c0u" (know [isUe, rrcInactive] ++ on rrcSuspended [staysInactive] ++ ends)
  ++ story 1500 "I0r3c1u" (know [isUe, rrcInactive, pendingTriggeredRequest] ++ on rrcSuspended [reinitiatesPending] ++ ends)
  ++ story 1600 "I0r4c0u" (know [isUe, rrcInactive] ++ on mobilityOrSelection [asInIdle] ++ ends)
  ++ story 1700 "I0r5c0u" (know [isUe, rrcInactive, triggerNasMessage] ++ lack [forPartialSlice, forValiditySlice, triggerUplinkData] ++ on needsConnection [asksRrcConnected] ++ ends)
  ++ story 1800 "I0r5c5u" (know [isUe, rrcInactive, triggerUplinkData] ++ lack [forPartialSlice, givenLocationValidity, triggerNasMessage] ++ on needsConnection [asksRrcConnected] ++ ends)
  ++ story 1900 "I0r5c10u" (know [isUe, rrcInactive, triggerPc5] ++ lack [triggerNasMessage, triggerUplinkData] ++ on needsConnection [asksRrcConnected] ++ ends)
  ++ story 2000 "I0r6c0u" (know [isUe, rrcInactive, triggerNasMessage, forPartialSlice] ++ lack [taInSliceList, triggerUplinkData] ++ on needsConnection [] [asksRrcConnected] ++ ends)
  ++ story 2100 "I0r6c2u" (know [isUe, rrcInactive, triggerUplinkData, forPartialSlice] ++ lack [taInSliceList, triggerNasMessage] ++ on needsConnection [] [asksRrcConnected] ++ ends)
  ++ story 2200 "I0r6c3u" (know [isUe, rrcInactive, triggerUplinkData, supportsLocationValidity, givenLocationValidity] ++ lack [insideNsAos, triggerNasMessage] ++ on needsConnection [] [asksRrcConnected] ++ ends)
  ++ story 2300 "I0r7c0u" (know [isUe, rrcInactive, triggerRcuRegistration] ++ on needsConnection [entersIdle, registrationAs55132] ++ ends)

def mmInactive0Subject : Subject where
  title := "5GMM: RRC inactive indication, suspend and resume, part 1"
  members := [⟨noInactiveInNbN1.watch⟩, ⟨inactiveWhenSuspended.watch⟩, ⟨restartsEcallTimersWhenInactive.watch⟩, ⟨staysInactiveWhenSuspendedAgain.watch⟩, ⟨restrictionsAsInIdle.watch⟩, ⟨asksConnectedWhenTriggered.watch⟩, ⟨noConnectedOutsideSlice.watch⟩, ⟨idleForRcuRegistration.watch⟩]
  scenario := mmInactive0Scenario
  together := Or.inr (by decide +kernel)

def mmInactive1Scenario : List Event :=
  story 1000 "I1r0c0u" (know [isUe, rrcInactive] ++ on rrcConnectedAgain [entersConnected .gpp] ++ ends)
  ++ story 1100 "I1r1c0u" (know [isUe, rrcInactive] ++ on selectsOtherPlmn [entersIdle] ++ ends)
  ++ story 1200 "I1r2c0u" (know [isUe, rrcInactive] ++ on entersEquivalent [] [entersIdle] ++ ends)
  ++ story 1300 "I1r3c0u" (know [isUe, rrcInactive] ++ on getsRefresh [entersIdle] ++ ends)
  ++ story 1400 "I1r4c0u" (know [isUe, rrcInactive] ++ lack [nasPending, uplinkDataPending] ++ on fallbackIndication [entersIdle, updateWithActive] ++ ends)
  ++ story 1500 "I1r5c0u" (know [isUe, rrcInactive, requestedForProcedure] ++ on fallbackIndication [entersIdle, proceedsPending] ++ ends)
  ++ story 1600 "I1r5c1u" (know [isUe, rrcInactive, requestedForProcedure, pendingWithoutRelease] ++ on fallbackIndication [uplinkStatusWithPending] ++ ends)
  ++ story 1700 "I1r6c0u" (know [isUe, rrcInactive, requestedForOther] ++ on fallbackIndication [entersIdle, serviceWithActive, proceedsAfterService] ++ ends)
  ++ story 1800 "I1r6c1u" (know [isUe, rrcInactive, requestedForOther, transportTriggered] ++ on fallbackIndication [includesTransportData] ++ ends)
  ++ story 1900 "I1r7c0u" (know [isUe, rrcInactive, uplinkDataPending] ++ lack [nasPending] ++ on fallbackIndication [entersIdle, serviceWithActive] ++ ends)

def mmInactive1Subject : Subject where
  title := "5GMM: RRC inactive indication, suspend and resume, part 2"
  members := [⟨connectedAgainFromInactive.watch⟩, ⟨idleOnOtherPlmn.watch⟩, ⟨notIdleOnEquivalent.watch⟩, ⟨idleOnRefresh.watch⟩, ⟨inactiveFallbackNothingPending.watch⟩, ⟨inactiveFallbackForProcedure.watch⟩, ⟨inactiveFallbackForOther.watch⟩, ⟨inactiveFallbackWithData.watch⟩]
  scenario := mmInactive1Scenario
  together := Or.inr (by decide +kernel)

def mmInactive2Scenario : List Event :=
  story 1000 "I2r0c0u" (know [isUe, rrcInactive, nonAllowedHere] ++ on fallbackIndication [handling535] ++ ends)
  ++ story 1100 "I2r1c0u" (know [isUe, rrcInactive, barredButEmergency] ++ on resumeFailed [staysInactive] ++ ends)
  ++ story 1200 "I2r2c0u" (know [isUe, rrcInactive] ++ lack [barredButEmergency] ++ on resumeFailed [entersIdle] ++ ends)
  ++ story 1300 "I2r2c2u" (know [isUe, rrcInactive, uplinkDataPending] ++ lack [barredButEmergency] ++ on resumeFailed [recoveryService] ++ ends)
  ++ story 1400 "I2r2c3u" (know [isUe, rrcInactive, pendingOtherProcedure] ++ lack [barredButEmergency] ++ on resumeFailed [recoveryService] ++ ends)
  ++ story 1500 "I2r3c0u" (know [isUe, rrcInactive] ++ on toRrcIdle [entersIdle] ++ ends)
  ++ story 1600 "I2r4c0u" (know [isUe, rrcInactive] ++ on selectsOtherRatCell [entersIdle, registrationAs55132] ++ ends)
  ++ story 1700 "I2r5c0u" (know [isUe, limitedAfterInactive] ++ lack [uplinkDataPending, signallingPending] ++ on entersNormalService [recoveryUpdate] ++ ends)
  ++ story 1800 "I2r6c0u" (know [isUe, rrcInactive, musimUe, declinesRanPaging] ++ on ranPagingIndication [rejectsRanPaging, givesPagingPreferences] ++ ends)
  ++ story 1900 "I2r7c0u" (know [isUe, rrcInactive] ++ on amfPaging [entersIdle, handlesAsPaging] ++ ends)

def mmInactive2Subject : Subject where
  title := "5GMM: RRC inactive indication, suspend and resume, part 3"
  members := [⟨inactiveFallbackAsServiceAreaSays.watch⟩, ⟨resumeFailureWhileBarred.watch⟩, ⟨resumeFailureRecovers.watch⟩, ⟨idleWhenRrcIdle.watch⟩, ⟨idleAndUpdateOnOtherRat.watch⟩, ⟨recoversAfterLimitedService.watch⟩, ⟨mayRejectRanPaging.watch⟩, ⟨idleOnAmfPaging.watch⟩]
  scenario := mmInactive2Scenario
  together := Or.inr (by decide +kernel)

def mmInactive3Scenario : List Event :=
  story 1000 "I3r0c0u" (know [isUe, rrcInactive, reconnectOnTimingChange] ++ on timingChange [asksRrcConnected] ++ ends)
  ++ story 1100 "I3r1c0u" (know [isUe, usesUserPlaneCiot] ++ on idleSuspendIndication [entersIdleSuspended] ++ ends)
  ++ story 1200 "I3r1c0n" (know [isNetwork, usesUserPlaneCiot] ++ on idleSuspendIndication [entersIdleSuspended] ++ ends)
  ++ story 1300 "I3r2c0u" (know [isUe, usesUserPlaneCiot] ++ on idleSuspendIndication [] [considersReleased, endsSecureExchange] ++ ends)
  ++ story 1400 "I3r2c0n" (know [isNetwork, usesUserPlaneCiot] ++ on idleSuspendIndication [] [considersReleased, endsSecureExchange] ++ ends)
  ++ story 1500 "I3r3c0u" (know [isUe, suspended, usesUserPlaneCiot, triggerRcuRegistration] ++ on needsInitialMessage [dropsSuspend, proceedsPending] ++ ends)
  ++ story 1600 "I3r3c1u" (know [isUe, suspended, usesUserPlaneCiot] ++ lack [triggerRcuRegistration] ++ on needsInitialMessage [asksResume] ++ ends)
  ++ story 1700 "I3r4c0u" (know [isUe, suspended, usesUserPlaneCiot] ++ on rrcResumed [entersConnected .gpp] ++ ends)
  ++ story 1800 "I3r4c1u" (know [isUe, suspended, usesUserPlaneCiot] ++ lack [pendingBareService] ++ on rrcResumed [ciphersPending, sendsPendingMessage] ++ ends)
  ++ story 1900 "I3r5c0u" (know [isUe, suspended, usesUserPlaneCiot, pendingBareService] ++ on rrcResumed [] [sendsPendingMessage] ++ ends)
  ++ story 2000 "I3r6c0u" (know [isUe, suspended, usesUserPlaneCiot] ++ lack [connected .gpp] ++ on fallbackIndication [dropsSuspend, sendsPendingMessage, asIfEstablishing] ++ ends)
  ++ story 2100 "I3r7c0u" (know [isUe, suspended, usesUserPlaneCiot, toldSuspended] ++ lack [rrcInactive] ++ on resumeFailed [entersIdleSuspended] ++ ends)
  ++ story 2200 "I3r7c1u" (know [isUe, suspended, usesUserPlaneCiot] ++ lack [toldSuspended, rrcInactive] ++ on resumeFailed [dropsSuspend] ++ ends)
  ++ story 2300 "I3r7c2u" (know [isUe, suspended, usesUserPlaneCiot, restartRequired] ++ lack [rrcInactive] ++ on resumeFailed [restartsProcedure] ++ ends)

def mmInactive3Subject : Subject where
  title := "5GMM: RRC inactive indication, suspend and resume, part 4"
  members := [⟨connectsOnTimingChange.watch⟩, ⟨suspendsOnIdleIndication.watch⟩, ⟨suspendKeepsConnection.watch⟩, ⟨rcuRegistrationDropsSuspend.watch⟩, ⟨connectedWhenResumed.watch⟩, ⟨bareServiceNotSent.watch⟩, ⟨fallbackAtResume.watch⟩, ⟨resumeFailureWithSuspend.watch⟩]
  scenario := mmInactive3Scenario
  together := Or.inr (by decide +kernel)

def mmInactive4Scenario : List Event :=
  story 1000 "I4r0c0n" (know [isNetwork, suspended, usesUserPlaneCiot] ++ on resumeRequested [entersConnected .gpp] ++ ends)

def mmInactive4Subject : Subject where
  title := "5GMM: RRC inactive indication, suspend and resume, part 5"
  members := [⟨networkConnectedOnResume.watch⟩]
  scenario := mmInactive4Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
