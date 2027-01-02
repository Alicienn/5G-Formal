import FiveG.Nas.Registration.Vocabulary

/-! The failures and abnormal cases of the registration for mobility and periodic registration update in the UE (24.501 5.5.1.3.6 to 5.5.1.3.7) -/
namespace FiveG.Nas

def emergencyUpdateFailsCases : List StepCase :=
  [([forUpdate, updatesForEmergencySession, failedByReject], [], [handlesAsIn "5.5.1.3.5"]),
   ([forUpdate, updatesForEmergencySession, failedByAuthReject], [], [handlesAuthenticationReject]),
   ([forUpdate, updatesForEmergencySession, failedByReject, samePlmnAsLast], [], [informsOrRegistersForEmergency]),
   ([forUpdate, updatesForEmergencySession, failedByAuthReject, samePlmnAsLast], [], [informsOrRegistersForEmergency]),
   ([forUpdate, updatesForEmergencySession, failedByCaseB], [], [handlesAsIn "5.5.1.3.7", tellsUpperNoAccess]),
   ([forUpdate, updatesForEmergencySession, failedByCaseCdeg], [], [handlesAsIn "5.5.1.3.7"]),
   ([forUpdate, updatesForEmergencySession, failedByCaseCdeg, samePlmnAsLast], [], [informsOrRegistersForEmergency])]

/-- When an update for an emergency PDU session is refused, fails by an AUTHENTICATION REJECT or by abnormal case b), c), d), e) or g), the UE acts as the clause for that case says; after case b) it informs the upper layers that it cannot access the network; in the other cases, still in the PLMN of its last update attempt, it either informs the upper layers or de-registers locally and attempts an initial registration for emergency services. -/
abbrev emergencyUpdateFails : Rule (Step updateForEmergencyFails) where
  sources := [⟨"24.501", "5.5.1.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyUpdateFailsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (updatesForEmergencySession, true), (failedByReject, true)], deed := handlesAsIn "5.5.1.3.5", done := true }
  broken := { facts := [(forUpdate, true), (updatesForEmergencySession, true), (failedByReject, true)], deed := handlesAsIn "5.5.1.3.5", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyUpdateFails.watch : Watch emergencyUpdateFails where read := fun es => onlyAbout (emergencyUpdateFailsCases.flatMap (·.2.2)) (ueSteps updateForEmergencyFails .whole es)

def fallbackUpdateFailsCases : List StepCase :=
  [([forUpdate, updatesForEmergencyFallback, failedByReject], [], [handlesAsIn "5.5.1.3.5"]),
   ([forUpdate, updatesForEmergencyFallback, failedByAuthReject], [], [handlesAuthenticationReject]),
   ([forUpdate, updatesForEmergencyFallback, failedByCaseB], [], [handlesAsIn "5.5.1.3.7", tellsUpperNoAccess]),
   ([forUpdate, updatesForEmergencyFallback, failedByCaseCdeg], [], [handlesAsIn "5.5.1.3.7"]),
   ([forUpdate, updatesForEmergencyFallback, failedByCaseCdeg, campedSamePlmn], [triesEutraAfter], [tellsUpperFailure]),
   ([forUpdate, updatesForEmergencyFallback, failedByReject, campedSamePlmn], [triesEutraAfter], [tellsUpperFailure]),
   ([forUpdate, updatesForEmergencyFallback, failedByAuthReject, campedSamePlmn], [triesEutraAfter], [tellsUpperFailure])]

/-- When an update for an emergency services fallback fails, the UE acts as the clause for the case says; after abnormal case b) it informs the upper layers that it cannot access the network; after case c), d), e) or g), a refusal or an AUTHENTICATION REJECT, if it does not try an E-UTRA cell and stays camped on a cell connected to 5GCN in the PLMN of its last attempt, it informs the upper layers of the failure. -/
abbrev fallbackUpdateFails : Rule (Step updateForEmergencyFails) where
  sources := [⟨"24.501", "5.5.1.3.6A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackUpdateFailsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (updatesForEmergencyFallback, true), (failedByReject, true)], deed := handlesAsIn "5.5.1.3.5", done := true }
  broken := { facts := [(forUpdate, true), (updatesForEmergencyFallback, true), (failedByReject, true)], deed := handlesAsIn "5.5.1.3.5", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackUpdateFails.watch : Watch fallbackUpdateFails where read := fun es => onlyAbout (fallbackUpdateFailsCases.flatMap (·.2.2)) (ueSteps updateForEmergencyFails .whole es)

def mayLeaveUpdateForFallbackCases : List StepCase :=
  [([forUpdate, fallbackPending], [updatesForEmergencySession, updatesForEmergencyFallback], [abortsForFallback])]

/-- With an emergency services fallback pending during an update started for neither of the two emergency reasons, the UE may abort the update, stop T3510, release the connection locally and act as for a refused update for the fallback. -/
abbrev mayLeaveUpdateForFallback : Rule (Step fallbackWaitsOnUpdate) where
  sources := [⟨"24.501", "5.5.1.3.6B"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayLeaveUpdateForFallbackCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (fallbackPending, true), (updatesForEmergencySession, false), (updatesForEmergencyFallback, false)], deed := abortsForFallback, done := true }
  broken := { facts := [(forUpdate, true), (fallbackPending, true), (updatesForEmergencySession, false), (updatesForEmergencyFallback, false)], deed := abortsForFallback, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayLeaveUpdateForFallback.watch : Watch mayLeaveUpdateForFallback where read := fun es => onlyAbout (mayLeaveUpdateForFallbackCases.flatMap (·.2.2)) (ueSteps fallbackWaitsOnUpdate .whole es)

def noUpdateInT3346Cases : List StepCase :=
  [([forUpdate], [connectedNow, pagedNow, notifiedOverNon3gpp, highPriority, emergencyHereOrComing, fallbackAsked, gotConfigurationCommand, exceptionInT3346, musimNeedsNewGuti, reportsCoverageGap], [startsUpdateAgain])]

/-- While T3346 runs, the UE does not start the update, except in 5GMM-CONNECTED mode, after a paging, after a NOTIFICATION over non-3GPP access while connected over it and idle over 3GPP access, configured for high priority access, with an emergency PDU session established or being established, asked for an emergency services fallback, on a CONFIGURATION UPDATE COMMAND, for exception data in NB-N1 mode as allowed, as a MUSIM UE needing a new 5G-GUTI, or to report unavailability for discontinuous coverage. -/
abbrev noUpdateInT3346 : Rule (Step needsUpdateInT3346) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noUpdateInT3346Cases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (connectedNow, false), (pagedNow, false), (notifiedOverNon3gpp, false), (highPriority, false), (emergencyHereOrComing, false), (fallbackAsked, false), (gotConfigurationCommand, false), (exceptionInT3346, false), (musimNeedsNewGuti, false), (reportsCoverageGap, false)], deed := startsUpdateAgain, done := false }
  broken := { facts := [(forUpdate, true), (connectedNow, false), (pagedNow, false), (notifiedOverNon3gpp, false), (highPriority, false), (emergencyHereOrComing, false), (fallbackAsked, false), (gotConfigurationCommand, false), (exceptionInT3346, false), (musimNeedsNewGuti, false), (reportsCoverageGap, false)], deed := startsUpdateAgain, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUpdateInT3346.watch : Watch noUpdateInT3346 where read := fun es => onlyAbout (noUpdateInT3346Cases.flatMap (·.2.2)) (ueSteps needsUpdateInT3346 .whole es)

def staysForUpdateBackOffCases : List StepCase :=
  [([forUpdate], [], [performs staysInCell, performs cellReselection]),
   ([forUpdate, forMmtelOrIms], [], [notifiesCongestion])]

/-- It stays in its cell with the normal cell reselection; if the update was for an MMTEL voice or video call or IMS registration signalling, or for recovering the connection during one, it tells the upper layers of the congestion. -/
abbrev staysForUpdateBackOff : Rule (Step needsUpdateInT3346) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase staysForUpdateBackOffCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := performs staysInCell, done := true }
  broken := { facts := [(forUpdate, true)], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysForUpdateBackOff.watch : Watch staysForUpdateBackOff where read := fun es => onlyAbout (staysForUpdateBackOffCases.flatMap (·.2.2)) (ueSteps needsUpdateInT3346 .whole es)

def noFollowOnInT3447Cases : List StepCase :=
  [([forUpdate, withFollowOnOrUplink], [pagedNow, highPriority, emergencyHereOrComing, fallbackAsked, musimNeedsNewGuti, exceptionByReporting], [startsUpdateWithFollowOn])]

/-- While T3447 runs, the UE does not start an update with the Uplink data status IE or the Follow-on request pending, unless paged, configured for high priority access, with an emergency PDU session established or being established, asked for an emergency services fallback, as a MUSIM UE needing a new 5G-GUTI, or for exception data in NB-N1 mode as allowed. -/
abbrev noFollowOnInT3447 : Rule (Step needsUpdateInT3447) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noFollowOnInT3447Cases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (withFollowOnOrUplink, true), (pagedNow, false), (highPriority, false), (emergencyHereOrComing, false), (fallbackAsked, false), (musimNeedsNewGuti, false), (exceptionByReporting, false)], deed := startsUpdateWithFollowOn, done := false }
  broken := { facts := [(forUpdate, true), (withFollowOnOrUplink, true), (pagedNow, false), (highPriority, false), (emergencyHereOrComing, false), (fallbackAsked, false), (musimNeedsNewGuti, false), (exceptionByReporting, false)], deed := startsUpdateWithFollowOn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFollowOnInT3447.watch : Watch noFollowOnInT3447 where read := fun es => onlyAbout (noFollowOnInT3447Cases.flatMap (·.2.2)) (ueSteps needsUpdateInT3447 .whole es)

def noFollowOnInT3448Cases : List StepCase :=
  [([forUpdate, withFollowOnIdle], [highPriority, cpOnlyPaged, exceptionByReporting, emergencyHereOrComing, fallbackAsked], [startsUpdateFollowOnOnly])]

/-- While T3448 runs, the UE in 5GMM-IDLE mode does not start an update with the Follow-on request pending, unless configured for high priority access, paged while using only control plane CIoT 5GS optimization, for exception data in NB-N1 mode as allowed, with an emergency PDU session established or being established, or asked for an emergency services fallback. -/
abbrev noFollowOnInT3448 : Rule (Step needsUpdateInT3448) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noFollowOnInT3448Cases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (withFollowOnIdle, true), (highPriority, false), (cpOnlyPaged, false), (exceptionByReporting, false), (emergencyHereOrComing, false), (fallbackAsked, false)], deed := startsUpdateFollowOnOnly, done := false }
  broken := { facts := [(forUpdate, true), (withFollowOnIdle, true), (highPriority, false), (cpOnlyPaged, false), (exceptionByReporting, false), (emergencyHereOrComing, false), (fallbackAsked, false)], deed := startsUpdateFollowOnOnly, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFollowOnInT3448.watch : Watch noFollowOnInT3448 where read := fun es => onlyAbout (noFollowOnInT3448Cases.flatMap (·.2.2)) (ueSteps needsUpdateInT3448 .whole es)

def staysForGapTimersCases : List StepCase :=
  [([forUpdate], [], [performs staysInCell, performs cellReselection])]

/-- It stays in its cell with the normal cell reselection. -/
abbrev staysForGapTimers : Rule (Step needsUpdateInT3447) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase staysForGapTimersCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := performs staysInCell, done := true }
  broken := { facts := [(forUpdate, true)], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysForGapTimers.watch : Watch staysForGapTimers where read := fun es => onlyAbout (staysForGapTimersCases.flatMap (·.2.2)) (ueSteps needsUpdateInT3447 .whole es)

/-- The cases of `staysForCpBackOff`.
Differs: FiveG.Nas.staysForGapTimersCases, the same cases for another rule -/
def staysForCpBackOffCases : List StepCase :=
  [([forUpdate], [], [performs staysInCell, performs cellReselection])]

/-- The same while T3448 runs. -/
abbrev staysForCpBackOff : Rule (Step needsUpdateInT3448) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase staysForCpBackOffCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := performs staysInCell, done := true }
  broken := { facts := [(forUpdate, true)], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysForCpBackOff.watch : Watch staysForCpBackOff where read := fun es => onlyAbout (staysForCpBackOffCases.flatMap (·.2.2)) (ueSteps needsUpdateInT3448 .whole es)

/-- The cases of `updatesAfterBackOff`.
Differs: FiveG.Nas.updatesAfterCongestionCases, the same cases for another rule -/
def updatesAfterBackOffCases : List StepCase :=
  [([forUpdate, updateStillNeeded], [], [startsUpdateAgain])]

/-- When T3447 expires or is stopped, or T3448 expires, the UE starts the update if it still needs it. -/
abbrev updatesAfterBackOff : Rule (Step backOffEndsForUpdate) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updatesAfterBackOffCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (updateStillNeeded, true)], deed := startsUpdateAgain, done := true }
  broken := { facts := [(forUpdate, true), (updateStillNeeded, true)], deed := startsUpdateAgain, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesAfterBackOff.watch : Watch updatesAfterBackOff where read := fun es => onlyAbout (updatesAfterBackOffCases.flatMap (·.2.2)) (ueSteps backOffEndsForUpdate .whole es)

def noUpdateWhenBarredCases : List StepCase :=
  [([forUpdate], [], [startsUpdateAgain, picksOtherCore])]

/-- When the access attempt is barred, the UE does not start the update, nor select another core network. -/
abbrev noUpdateWhenBarred : Rule (Step updateBarred) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noUpdateWhenBarredCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true)], deed := startsUpdateAgain, done := false }
  broken := { facts := [(forUpdate, true)], deed := startsUpdateAgain, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUpdateWhenBarred.watch : Watch noUpdateWhenBarred where read := fun es => onlyAbout (noUpdateWhenBarredCases.flatMap (·.2.2)) (ueSteps updateBarred .whole es)

/-- The cases of `staysWhenBarred`.
Differs: FiveG.Nas.staysForGapTimersCases, the same cases for another rule; FiveG.Nas.staysForCpBackOffCases, the same cases for another rule -/
def staysWhenBarredCases : List StepCase :=
  [([forUpdate], [], [performs staysInCell, performs cellReselection])]

/-- It stays in its cell with the normal cell reselection. -/
abbrev staysWhenBarred : Rule (Step updateBarred) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase staysWhenBarredCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := performs staysInCell, done := true }
  broken := { facts := [(forUpdate, true)], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysWhenBarred.watch : Watch staysWhenBarred where read := fun es => onlyAbout (staysWhenBarredCases.flatMap (·.2.2)) (ueSteps updateBarred .whole es)

def actsOnWideBarringInUpdateCases : List StepCase :=
  [([forUpdate], [requestWasSent], [actsAsBarred]),
   ([forUpdate, requestWasSent], [], [actsAsLayerFailure])]

/-- Under a barring of all categories but 0, or but 0 and 2, the UE acts as for case b) before sending the request, and as for case e) after. -/
abbrev actsOnWideBarringInUpdate : Rule (Step updateBarredWidely) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase actsOnWideBarringInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (requestWasSent, false)], deed := actsAsBarred, done := true }
  broken := { facts := [(forUpdate, true), (requestWasSent, false)], deed := actsAsBarred, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actsOnWideBarringInUpdate.watch : Watch actsOnWideBarringInUpdate where read := fun es => onlyAbout (actsOnWideBarringInUpdateCases.flatMap (·.2.2)) (ueSteps updateBarredWidely .whole es)

/-- The cases of `updatesAfterBarring`.
Differs: FiveG.Nas.updatesAfterCongestionCases, the same cases for another rule; FiveG.Nas.updatesAfterBackOffCases, the same cases for another rule -/
def updatesAfterBarringCases : List StepCase :=
  [([forUpdate, updateStillNeeded], [], [startsUpdateAgain])]

/-- When the barring is alleviated for the category of the attempt, the UE starts the update if it still needs it. -/
abbrev updatesAfterBarring : Rule (Step updateBarringEnds) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updatesAfterBarringCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (updateStillNeeded, true)], deed := startsUpdateAgain, done := true }
  broken := { facts := [(forUpdate, true), (updateStillNeeded, true)], deed := startsUpdateAgain, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesAfterBarring.watch : Watch updatesAfterBarring where read := fun es => onlyAbout (updatesAfterBarringCases.flatMap (·.2.2)) (ueSteps updateBarringEnds .whole es)

def abortsUpdateOnTimeoutCases : List StepCase :=
  [([forUpdate], [], [abortsUpdateProcedure, releasesNasHere]),
   ([forUpdate, updatesForEmergencyFallback], [], [tellsFallbackFailed])]

/-- When T3510 expires, the UE aborts the update and releases the connection locally; if it updated for an emergency services fallback, it informs the upper layers that the fallback failed. -/
abbrev abortsUpdateOnTimeout : Rule (Step updateTimesOut) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase abortsUpdateOnTimeoutCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := true }
  broken := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsUpdateOnTimeout.watch : Watch abortsUpdateOnTimeout where read := fun es => onlyAbout (abortsUpdateOnTimeoutCases.flatMap (·.2.2)) (ueSteps updateTimesOut .whole es)

def treatsOddCauseInUpdateCases : List StepCase :=
  [([forUpdate, oddUpdateCause], [], [takesUpdateRejectAsAbnormal])]

/-- A cause that 5.5.1.3.5 does not treat makes the REGISTRATION REJECT an abnormal case of 5.5.1.3.7. -/
abbrev treatsOddCauseInUpdate : Rule (Step updateGetsCause) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase treatsOddCauseInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (oddUpdateCause, true)], deed := takesUpdateRejectAsAbnormal, done := true }
  broken := { facts := [(forUpdate, true), (oddUpdateCause, true)], deed := takesUpdateRejectAsAbnormal, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def treatsOddCauseInUpdate.watch : Watch treatsOddCauseInUpdate where read := fun es => onlyAbout (treatsOddCauseInUpdateCases.flatMap (·.2.2)) (ueSteps updateGetsCause .whole es)

def shouldStopUpdatingCases : List StepCase :=
  [([forUpdate, causeIs 95], [], [setsAttemptsToFive]),
   ([forUpdate, causeIs 96], [], [setsAttemptsToFive]),
   ([forUpdate, causeIs 97], [], [setsAttemptsToFive]),
   ([forUpdate, causeIs 99], [], [setsAttemptsToFive]),
   ([forUpdate, causeIs 111], [], [setsAttemptsToFive])]

/-- On #95, #96, #97, #99 or #111 the UE should set the registration attempt counter to 5. -/
abbrev shouldStopUpdating : Rule (Step updateGetsCause) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldStopUpdatingCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (causeIs 95, true)], deed := setsAttemptsToFive, done := true }
  broken := { facts := [(forUpdate, true), (causeIs 95, true)], deed := setsAttemptsToFive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldStopUpdating.watch : Watch shouldStopUpdating where read := fun es => onlyAbout (shouldStopUpdatingCases.flatMap (·.2.2)) (ueSteps updateGetsCause .whole es)

def retriesUpdateAsConfiguredCases : List StepCase :=
  [([forUpdate, inHomeCountryOrSubscribed, retryConfigured], [updatesForEmergencySession, updatesForEmergencyFallback, emergencySession], [countsLayerFailure, abortsUpdateProcedure]),
   ([forUpdate, inHomeCountryOrSubscribed, retryConfigured, layerCountBelow], [updatesForEmergencySession, updatesForEmergencyFallback, emergencySession], [timesT3511ByMin]),
   ([forUpdate, inHomeCountryOrSubscribed, retryConfigured, layerCountReached], [updatesForEmergencySession, updatesForEmergencyFallback, emergencySession], [timesT3502ByMax, setsAttemptsToFive])]

/-- When the RRC connection fails, in its home country, an EHPLMN or its subscribed SNPN, for an update for neither emergency reason, without an emergency PDU session, and with CustomLLFailureRetry5G, the UE counts the failure and aborts the update; below MaxMinRetry it times T3511 by MinRetryTimer, at it, T3502 by MaxRetryTimer, and sets the registration attempt counter to 5. -/
abbrev retriesUpdateAsConfigured : Rule (Step updateNoRrc) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase retriesUpdateAsConfiguredCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (inHomeCountryOrSubscribed, true), (retryConfigured, true), (updatesForEmergencySession, false), (updatesForEmergencyFallback, false), (emergencySession, false)], deed := countsLayerFailure, done := true }
  broken := { facts := [(forUpdate, true), (inHomeCountryOrSubscribed, true), (retryConfigured, true), (updatesForEmergencySession, false), (updatesForEmergencyFallback, false), (emergencySession, false)], deed := countsLayerFailure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retriesUpdateAsConfigured.watch : Watch retriesUpdateAsConfigured where read := fun es => onlyAbout (retriesUpdateAsConfiguredCases.flatMap (·.2.2)) (ueSteps updateNoRrc .whole es)

def abortsUpdateOnLayerLossCases : List StepCase :=
  [([forUpdate], [], [abortsUpdateProcedure])]

/-- On a lower layer failure or a release of the connection before the answer, the UE aborts the update. -/
abbrev abortsUpdateOnLayerLoss : Rule (Step updateLosesLayer) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase abortsUpdateOnLayerLossCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := true }
  broken := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsUpdateOnLayerLoss.watch : Watch abortsUpdateOnLayerLoss where read := fun es => onlyAbout (abortsUpdateOnLayerLossCases.flatMap (·.2.2)) (ueSteps updateLosesLayer .whole es)

def restartsOnSuspensionCases : List StepCase :=
  [([forUpdate], [], [abortsUpdateProcedure, restartsUpdateAtOnce, setsUpdateStatus notUpdated])]

/-- When the RRC connection is suspended without a cell change before the answer, the UE aborts the update, initiates it again at once and sets 5U2 NOT UPDATED. -/
abbrev restartsOnSuspension : Rule (Step updateSuspended) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restartsOnSuspensionCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := true }
  broken := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsOnSuspension.watch : Watch restartsOnSuspension where read := fun es => onlyAbout (restartsOnSuspensionCases.flatMap (·.2.2)) (ueSteps updateSuspended .whole es)

def countsUpdateFailureCases : List StepCase :=
  [([forUpdate, runsT3510Still], [], [stopsT3510Now]),
   ([forUpdate], [updatesForEmergencySession, updatesForEmergencyFallback, attemptsWereFive, failedByD1], [countsAttempt])]

/-- After cases c), d), d1) and e), the UE stops T3510 and, for an update for neither emergency reason and not after d1), increments the registration attempt counter unless it was already 5. -/
abbrev countsUpdateFailure : Rule (Step updateFailed) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase countsUpdateFailureCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (runsT3510Still, true)], deed := stopsT3510Now, done := true }
  broken := { facts := [(forUpdate, true), (runsT3510Still, true)], deed := stopsT3510Now, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsUpdateFailure.watch : Watch countsUpdateFailure where read := fun es => onlyAbout (countsUpdateFailureCases.flatMap (·.2.2)) (ueSteps updateFailed .whole es)

def noCountBeyondFiveCases : List StepCase :=
  [([forUpdate, attemptsWereFive], [], [countsAttempt])]

/-- It does not increment it when it was already 5. -/
abbrev noCountBeyondFive : Rule (Step updateFailed) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noCountBeyondFiveCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (attemptsWereFive, true)], deed := countsAttempt, done := false }
  broken := { facts := [(forUpdate, true), (attemptsWereFive, true)], deed := countsAttempt, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCountBeyondFive.watch : Watch noCountBeyondFive where read := fun es => onlyAbout (noCountBeyondFiveCases.flatMap (·.2.2)) (ueSteps updateFailed .whole es)

def retriesUpdateLaterCases : List StepCase :=
  [([forUpdate, attemptsBelowFive, servingTaiOutside], [], [startsT3511Now, setsUpdateStatus notUpdated, enters attemptingUpdate]),
   ([forUpdate, attemptsBelowFive, statusOtherThanUpdated], [], [startsT3511Now, setsUpdateStatus notUpdated, enters attemptingUpdate]),
   ([forUpdate, attemptsBelowFive, triggeredByCgnv], [], [startsT3511Now, setsUpdateStatus notUpdated, enters attemptingUpdate]),
   ([forUpdate, attemptsBelowFive], [servingTaiOutside, statusOtherThanUpdated, triggeredByCgnv, afterS1Change], [keepsUpdatedNormal, startsT3511Now]),
   ([forUpdate, attemptsBelowFive, afterS1Change], [servingTaiOutside, statusOtherThanUpdated, triggeredByCgnv], [setsUpdateStatus notUpdated, enters attemptingUpdate, startsT3511Now]),
   ([forUpdate, attemptsBelowFive, over .gpp, singleRegistration], [], [epsAsTauFailureBelowFive])]

/-- Below 5 attempts: outside its TAI list, without 5U1 UPDATED, or after case c), g), n) or v), the UE starts T3511, sets 5U2 NOT UPDATED and enters 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE; otherwise it keeps 5U1 UPDATED, enters NORMAL-SERVICE or NON-ALLOWED-SERVICE and starts T3511, except after a change from S1 mode, where it sets 5U2 NOT UPDATED, enters ATTEMPTING-REGISTRATION-UPDATE and starts T3511. Over 3GPP access in single-registration mode it also handles the EPS update status as 24.301 says. -/
abbrev retriesUpdateLater : Rule (Step updateFailed) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase retriesUpdateLaterCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (attemptsBelowFive, true), (servingTaiOutside, true)], deed := startsT3511Now, done := true }
  broken := { facts := [(forUpdate, true), (attemptsBelowFive, true), (servingTaiOutside, true)], deed := startsT3511Now, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retriesUpdateLater.watch : Watch retriesUpdateLater where read := fun es => onlyAbout (retriesUpdateLaterCases.flatMap (·.2.2)) (ueSteps updateFailed .whole es)

def mayStopT3511Cases : List StepCase :=
  [([forUpdate, attemptsBelowFive, harmlessTriggerOnly, entersConnectedOrS1], [servingTaiOutside, statusOtherThanUpdated, afterS1Change], [stopsT3511Now])]

/-- Kept in 5U1 UPDATED after an update only for periodic updating, an RRC connection failure, a fallback indication or entering a cell of an equivalent PLMN with RRC inactive indication, without MICO or eDRX asked, the UE may stop T3511 when it enters 5GMM-CONNECTED mode or changes to S1 mode. -/
abbrev mayStopT3511 : Rule (Step updateFailed) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayStopT3511Cases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (attemptsBelowFive, true), (harmlessTriggerOnly, true), (entersConnectedOrS1, true), (servingTaiOutside, false), (statusOtherThanUpdated, false), (afterS1Change, false)], deed := stopsT3511Now, done := true }
  broken := { facts := [(forUpdate, true), (attemptsBelowFive, true), (harmlessTriggerOnly, true), (entersConnectedOrS1, true), (servingTaiOutside, false), (statusOtherThanUpdated, false), (afterS1Change, false)], deed := stopsT3511Now, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStopT3511.watch : Watch mayStopT3511 where read := fun es => onlyAbout (mayStopT3511Cases.flatMap (·.2.2)) (ueSteps updateFailed .whole es)

def givesUpUpdateForNowCases : List StepCase :=
  [([forUpdate, attemptsAtFive], [t3502IsZero], [startsT3502Now]),
   ([forUpdate, attemptsAtFive], [], [setsUpdateStatus notUpdated, entersAttemptingUpdateMaySearch]),
   ([forUpdate, attemptsAtFive], [samePlmnOnBoth], [deletes equivalentPlmns, deletes equivalentSnpns]),
   ([forUpdate, attemptsAtFive, t3502IsZero], [], [actsAsT3502Over]),
   ([forUpdate, attemptsAtFive, singleRegistration, overOrdinaryNgran], [], [epsAsTauFailureAtFive]),
   ([forUpdate, attemptsAtFive, singleRegistration, overOrdinaryNgran], [wentToPlmnSearch], [triesEutran]),
   ([forUpdate, attemptsAtFive, singleRegistration, overSatelliteNgran], [], [emmAsSatelliteTauFailure])]

/-- At 5 attempts the UE starts T3502 unless its value is zero, where it acts as on its expiry; sets 5U2 NOT UPDATED; deletes its lists of equivalent PLMNs and SNPNs unless registered to the same PLMN over both accesses; and enters ATTEMPTING-REGISTRATION-UPDATE or, at its option, PLMN-SEARCH. In single-registration mode it handles its EPS or EMM parameters as 24.301 says, and over non-satellite cells, unless it went to PLMN-SEARCH, attempts to select E-UTRAN. -/
abbrev givesUpUpdateForNow : Rule (Step updateFailed) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesUpUpdateForNowCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (attemptsAtFive, true), (t3502IsZero, false)], deed := startsT3502Now, done := true }
  broken := { facts := [(forUpdate, true), (attemptsAtFive, true), (t3502IsZero, false)], deed := startsT3502Now, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesUpUpdateForNow.watch : Watch givesUpUpdateForNow where read := fun es => onlyAbout (givesUpUpdateForNowCases.flatMap (·.2.2)) (ueSteps updateFailed .whole es)

def mayTurnAwayAfterUpdatesCases : List StepCase :=
  [([forUpdate, attemptsAtFive, singleRegistration, overOrdinaryNgran], [], [disablesN1ForFailure]),
   ([forUpdate, attemptsAtFive, singleRegistration, overSatelliteNgran], [], [triesOtherRadio, disablesSatelliteForFailure])]

/-- It may then disable the N1 mode capability; via satellite, it may try non-satellite NG-RAN or E-UTRAN and disable the satellite NG-RAN capability. -/
abbrev mayTurnAwayAfterUpdates : Rule (Step updateFailed) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayTurnAwayAfterUpdatesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (attemptsAtFive, true), (singleRegistration, true), (overOrdinaryNgran, true)], deed := disablesN1ForFailure, done := true }
  broken := { facts := [(forUpdate, true), (attemptsAtFive, true), (singleRegistration, true), (overOrdinaryNgran, true)], deed := disablesN1ForFailure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTurnAwayAfterUpdates.watch : Watch mayTurnAwayAfterUpdates where read := fun es => onlyAbout (mayTurnAwayAfterUpdatesCases.flatMap (·.2.2)) (ueSteps updateFailed .whole es)

def updatesAgainAfterT3511Cases : List StepCase :=
  [([forUpdate], [], [startsUpdateAgain])]

/-- When T3511 expires, the UE starts the update again. -/
abbrev updatesAgainAfterT3511 : Rule (Step t3511OverUpdate) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updatesAgainAfterT3511Cases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := startsUpdateAgain, done := true }
  broken := { facts := [(forUpdate, true)], deed := startsUpdateAgain, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesAgainAfterT3511.watch : Watch updatesAgainAfterT3511 where read := fun es => onlyAbout (updatesAgainAfterT3511Cases.flatMap (·.2.2)) (ueSteps t3511OverUpdate .whole es)

/-- The cases of `restartsOnTaiChange`.
Differs: FiveG.Nas.restartsOnSuspensionCases, the same cases for another rule -/
def restartsOnTaiChangeCases : List StepCase :=
  [([forUpdate], [], [abortsUpdateProcedure, restartsUpdateAtOnce, setsUpdateStatus notUpdated])]

/-- If the current TAI changes before the update is completed, the UE aborts it, initiates it again at once and sets 5U2 NOT UPDATED. -/
abbrev restartsOnTaiChange : Rule (Step taiChangesInUpdate) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restartsOnTaiChangeCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := true }
  broken := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsOnTaiChange.watch : Watch restartsOnTaiChange where read := fun es => onlyAbout (restartsOnTaiChangeCases.flatMap (·.2.2)) (ueSteps taiChangesInUpdate .whole es)

def settlesDeregistrationCollisionCases : List StepCase :=
  [([forUpdate], [deregCauseListed], [progressesDeregistrationHere]),
   ([forUpdate, deregCauseListed], [], [progressesUpdateHere])]

/-- A DEREGISTRATION REQUEST from the network before the update is completed makes the UE abort the update and progress the de-registration, unless its cause is #11, #12, #13, #15, #36, #62, #74, #75 or #78, where it progresses the update and aborts the de-registration. -/
abbrev settlesDeregistrationCollision : Rule (Step updateMeetsDeregistration) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase settlesDeregistrationCollisionCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (deregCauseListed, false)], deed := progressesDeregistrationHere, done := true }
  broken := { facts := [(forUpdate, true), (deregCauseListed, false)], deed := progressesDeregistrationHere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def settlesDeregistrationCollision.watch : Watch settlesDeregistrationCollision where read := fun es => onlyAbout (settlesDeregistrationCollisionCases.flatMap (·.2.2)) (ueSteps updateMeetsDeregistration .whole es)

/-- The cases of `restartsOnRequestLoss`.
Differs: FiveG.Nas.restartsOnSuspensionCases, the same cases for another rule; FiveG.Nas.restartsOnTaiChangeCases, the same cases for another rule -/
def restartsOnRequestLossCases : List StepCase :=
  [([forUpdate], [], [abortsUpdateProcedure, restartsUpdateAtOnce, setsUpdateStatus notUpdated])]

/-- On a transmission failure of the REGISTRATION REQUEST, or an RRC suspension with a cell change, the UE aborts the update, initiates it again at once and sets 5U2 NOT UPDATED. -/
abbrev restartsOnRequestLoss : Rule (Step updateRequestNotSent) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restartsOnRequestLossCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := true }
  broken := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsOnRequestLoss.watch : Watch restartsOnRequestLoss where read := fun es => onlyAbout (restartsOnRequestLossCases.flatMap (·.2.2)) (ueSteps updateRequestNotSent .whole es)

def restartsOnCompleteLossCases : List StepCase :=
  [([forUpdate], [inTaiList], [abortsUpdateProcedure, restartsUpdateAtOnce, setsUpdateStatus notUpdated])]

/-- On a transmission failure of the REGISTRATION COMPLETE with a change of TAI, out of the TAI list, the UE aborts the update, initiates it again at once and sets 5U2 NOT UPDATED. -/
abbrev restartsOnCompleteLoss : Rule (Step updateCompleteNotSent) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restartsOnCompleteLossCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (inTaiList, false)], deed := abortsUpdateProcedure, done := true }
  broken := { facts := [(forUpdate, true), (inTaiList, false)], deed := abortsUpdateProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsOnCompleteLoss.watch : Watch restartsOnCompleteLoss where read := fun es => onlyAbout (restartsOnCompleteLossCases.flatMap (·.2.2)) (ueSteps updateCompleteNotSent .whole es)

def leavesDuringUpdateCases : List StepCase :=
  [([forUpdate, leavesBySwitchOff, deregSameAccess], [], [deregistersWithSameIdentity]),
   ([forUpdate, leavesBySwitchOff], [deregSameAccess], [progressesBothHere]),
   ([forUpdate], [leavesBySwitchOff], [deregistersAfterUpdate])]

/-- For a de-registration by switch off, USIM removal or an entry update in the list of subscriber data, over the access of the update, the UE aborts the update and de-registers with the identity of the REGISTRATION REQUEST; over the other access it progresses both; for another de-registration, it de-registers after the update succeeds. -/
abbrev leavesDuringUpdate : Rule (Step updateMustLeave) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesDuringUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (leavesBySwitchOff, true), (deregSameAccess, true)], deed := deregistersWithSameIdentity, done := true }
  broken := { facts := [(forUpdate, true), (leavesBySwitchOff, true), (deregSameAccess, true)], deed := deregistersWithSameIdentity, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesDuringUpdate.watch : Watch leavesDuringUpdate where read := fun es => onlyAbout (leavesDuringUpdateCases.flatMap (·.2.2)) (ueSteps updateMustLeave .whole es)

def leavesLocalizedInUpdateCases : List StepCase :=
  [([forUpdate], [updatesForEmergencySession], [resets registrationCounter, stopsT3510Now, abortsUpdateProcedure, releasesNasHere, entersRegisteredLimitedOrSearch])]

/-- When access for localized services in the registered SNPN ends during an update not for an emergency PDU session, the UE resets the registration attempt counter, stops T3510, aborts the update, releases the connection locally and enters 5GMM-REGISTERED.LIMITED-SERVICE or PLMN-SEARCH to select an SNPN. -/
abbrev leavesLocalizedInUpdate : Rule (Step localizedEndsInUpdate) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesLocalizedInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (updatesForEmergencySession, false)], deed := resets registrationCounter, done := true }
  broken := { facts := [(forUpdate, true), (updatesForEmergencySession, false)], deed := resets registrationCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesLocalizedInUpdate.watch : Watch leavesLocalizedInUpdate where read := fun es => onlyAbout (leavesLocalizedInUpdateCases.flatMap (·.2.2)) (ueSteps localizedEndsInUpdate .whole es)

def leavesAfterTsorCmCases : List StepCase :=
  [([forUpdate], [], [deregistersAfterUpdate])]

/-- When the last Tsor-cm timer ends during an update, the UE de-registers after the update succeeds. -/
abbrev leavesAfterTsorCm : Rule (Step tsorCmEndsInUpdate) where
  sources := [⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesAfterTsorCmCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := deregistersAfterUpdate, done := true }
  broken := { facts := [(forUpdate, true)], deed := deregistersAfterUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesAfterTsorCm.watch : Watch leavesAfterTsorCm where read := fun es => onlyAbout (leavesAfterTsorCmCases.flatMap (·.2.2)) (ueSteps tsorCmEndsInUpdate .whole es)

end FiveG.Nas
