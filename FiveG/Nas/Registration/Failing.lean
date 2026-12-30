import FiveG.Nas.Registration.Vocabulary

/-! The abnormal cases of the initial registration in the UE (24.501 5.5.1.2.7) -/
namespace FiveG.Nas

def notInT3346Cases : List StepCase :=
  [([], [highPriority, initialIsEmergency, askedToReregister, exceptionInT3346, initialForEmergencySession], [startsInitialProcedure])]

/-- While T3346 runs, the UE does not start the initial registration, unless it is configured for high priority access in the selected network, was told to register again, has an exceptional event to report with a T3346 not started on such a connection, or needs emergency services or an emergency PDU session. -/
abbrev notInT3346 : Rule (Step needsInitialInT3346) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notInT3346Cases
  demands x := x.done = false
  respected := { facts := [(highPriority, false), (initialIsEmergency, false), (askedToReregister, false), (exceptionInT3346, false), (initialForEmergencySession, false)], deed := startsInitialProcedure, done := false }
  broken := { facts := [(highPriority, false), (initialIsEmergency, false), (askedToReregister, false), (exceptionInT3346, false), (initialForEmergencySession, false)], deed := startsInitialProcedure, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notInT3346.watch : Watch notInT3346 where read := fun es => onlyAbout (notInT3346Cases.flatMap (·.2.2)) (ueSteps needsInitialInT3346 .whole es)

def notInT3447Cases : List StepCase :=
  [([], [highPriority, initialIsEmergency, exceptionInT3447], [startsWithFollowOn])]

/-- While T3447 runs, the UE does not start it with follow-on request pending, unless it is configured for high priority access, needs emergency services or has an exceptional event that it may report. -/
abbrev notInT3447 : Rule (Step needsInitialInT3447) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notInT3447Cases
  demands x := x.done = false
  respected := { facts := [(highPriority, false), (initialIsEmergency, false), (exceptionInT3447, false)], deed := startsWithFollowOn, done := false }
  broken := { facts := [(highPriority, false), (initialIsEmergency, false), (exceptionInT3447, false)], deed := startsWithFollowOn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notInT3447.watch : Watch notInT3447 where read := fun es => onlyAbout (notInT3447Cases.flatMap (·.2.2)) (ueSteps needsInitialInT3447 .whole es)

def waitsInCellForT3346Cases : List StepCase :=
  [([], [], [performs staysInCell, performs cellReselection])]

/-- While T3346 runs, the UE stays in its cell and reselects cells as usual. -/
abbrev waitsInCellForT3346 : Rule (Step needsInitialInT3346) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase waitsInCellForT3346Cases
  demands x := x.done = true
  respected := { facts := [], deed := performs staysInCell, done := true }
  broken := { facts := [], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsInCellForT3346.watch : Watch waitsInCellForT3346 where read := fun es => onlyAbout (waitsInCellForT3346Cases.flatMap (·.2.2)) (ueSteps needsInitialInT3346 .whole es)

/-- The cases of `waitsInCellForT3447`.
Differs: FiveG.Nas.waitsInCellForT3346Cases, the same cases for another rule -/
def waitsInCellForT3447Cases : List StepCase :=
  [([], [], [performs staysInCell, performs cellReselection])]

/-- While T3447 runs, the UE stays in its cell and reselects cells as usual. -/
abbrev waitsInCellForT3447 : Rule (Step needsInitialInT3447) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase waitsInCellForT3447Cases
  demands x := x.done = true
  respected := { facts := [], deed := performs staysInCell, done := true }
  broken := { facts := [], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsInCellForT3447.watch : Watch waitsInCellForT3447 where read := fun es => onlyAbout (waitsInCellForT3447Cases.flatMap (·.2.2)) (ueSteps needsInitialInT3447 .whole es)

def startsAfterT3447Cases : List StepCase :=
  [([initialStillNeeded], [], [startsInitialProcedure])]

/-- When T3447 expires or is stopped, the UE starts the initial registration if it is still necessary. -/
abbrev startsAfterT3447 : Rule (Step t3447Over) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsAfterT3447Cases
  demands x := x.done = true
  respected := { facts := [(initialStillNeeded, true)], deed := startsInitialProcedure, done := true }
  broken := { facts := [(initialStillNeeded, true)], deed := startsInitialProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsAfterT3447.watch : Watch startsAfterT3447 where read := fun es => onlyAbout (startsAfterT3447Cases.flatMap (·.2.2)) (ueSteps t3447Over .whole es)

def notWhenBarredCases : List StepCase :=
  [([], [], [startsInitialProcedure, picksOtherCore])]

/-- When its access attempt is barred, the UE does not start the initial registration, and does not take the barring as a reason to select another core network type. -/
abbrev notWhenBarred : Rule (Step initialBarred) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notWhenBarredCases
  demands x := x.done = false
  respected := { facts := [], deed := startsInitialProcedure, done := false }
  broken := { facts := [], deed := startsInitialProcedure, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notWhenBarred.watch : Watch notWhenBarred where read := fun es => onlyAbout (notWhenBarredCases.flatMap (·.2.2)) (ueSteps initialBarred .whole es)

/-- The cases of `waitsInCellWhenBarred`.
Differs: FiveG.Nas.waitsInCellForT3346Cases, the same cases for another rule; FiveG.Nas.waitsInCellForT3447Cases, the same cases for another rule -/
def waitsInCellWhenBarredCases : List StepCase :=
  [([], [], [performs staysInCell, performs cellReselection])]

/-- When its access attempt is barred, the UE stays in its cell and reselects cells as usual. -/
abbrev waitsInCellWhenBarred : Rule (Step initialBarred) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase waitsInCellWhenBarredCases
  demands x := x.done = true
  respected := { facts := [], deed := performs staysInCell, done := true }
  broken := { facts := [], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsInCellWhenBarred.watch : Watch waitsInCellWhenBarred where read := fun es => onlyAbout (waitsInCellWhenBarredCases.flatMap (·.2.2)) (ueSteps initialBarred .whole es)

def actsOnWideBarringCases : List StepCase :=
  [([], [requestWasSent], [actsAsBarred]),
   ([requestWasSent], [], [actsAsLayerFailure])]

/-- When all access categories are barred but 0, or but 0 and 2, and that of the attempt is none of these, the UE proceeds as for a barred attempt if it has not sent the REGISTRATION REQUEST, and otherwise as for a lower layer failure. -/
abbrev actsOnWideBarring : Rule (Step initialBarredWidely) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase actsOnWideBarringCases
  demands x := x.done = true
  respected := { facts := [(requestWasSent, false)], deed := actsAsBarred, done := true }
  broken := { facts := [(requestWasSent, false)], deed := actsAsBarred, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actsOnWideBarring.watch : Watch actsOnWideBarring where read := fun es => onlyAbout (actsOnWideBarringCases.flatMap (·.2.2)) (ueSteps initialBarredWidely .whole es)

/-- The cases of `startsAfterBarring`.
Differs: FiveG.Nas.startsAfterT3447Cases, the same cases for another rule -/
def startsAfterBarringCases : List StepCase :=
  [([initialStillNeeded], [], [startsInitialProcedure])]

/-- When the barring ends for its access category, the UE starts the initial registration if it still needs it. -/
abbrev startsAfterBarring : Rule (Step initialBarringEnds) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsAfterBarringCases
  demands x := x.done = true
  respected := { facts := [(initialStillNeeded, true)], deed := startsInitialProcedure, done := true }
  broken := { facts := [(initialStillNeeded, true)], deed := startsInitialProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsAfterBarring.watch : Watch startsAfterBarring where read := fun es => onlyAbout (startsAfterBarringCases.flatMap (·.2.2)) (ueSteps initialBarringEnds .whole es)

def abortsOnFailureCases : List StepCase :=
  [([], [], [abortsInitialProcedure]),
   ([], [initialIsEmergency, initialMovesEmergency], [releasesNasHere])]

/-- On the expiry of T3510, the UE aborts the initial registration and releases locally the NAS signalling connection, this last unless the request is for emergency services or to move an existing emergency PDU session. -/
abbrev abortsOnFailure : Rule (Step initialTimesOut) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase abortsOnFailureCases
  demands x := x.done = true
  respected := { facts := [], deed := abortsInitialProcedure, done := true }
  broken := { facts := [], deed := abortsInitialProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsOnFailure.watch : Watch abortsOnFailure where read := fun es => onlyAbout (abortsOnFailureCases.flatMap (·.2.2)) (ueSteps initialTimesOut .whole es)

def treatsOtherCauseCases : List StepCase :=
  [([oddCauseValue], [], [takesRejectAsAbnormalCase])]

/-- A 5GMM cause value that 5.5.1.2.5 does not treat is an abnormal case. -/
abbrev treatsOtherCause : Rule (Step initialGetsCause) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase treatsOtherCauseCases
  demands x := x.done = true
  respected := { facts := [(oddCauseValue, true)], deed := takesRejectAsAbnormalCase, done := true }
  broken := { facts := [(oddCauseValue, true)], deed := takesRejectAsAbnormalCase, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def treatsOtherCause.watch : Watch treatsOtherCause where read := fun es => onlyAbout (treatsOtherCauseCases.flatMap (·.2.2)) (ueSteps initialGetsCause .whole es)

def shouldStopTryingCases : List StepCase :=
  [([causeIs 95], [initialIsEmergency, initialMovesEmergency], [setsAttemptsToFive]),
   ([causeIs 96], [initialIsEmergency, initialMovesEmergency], [setsAttemptsToFive]),
   ([causeIs 97], [initialIsEmergency, initialMovesEmergency], [setsAttemptsToFive]),
   ([causeIs 99], [initialIsEmergency, initialMovesEmergency], [setsAttemptsToFive]),
   ([causeIs 111], [initialIsEmergency, initialMovesEmergency], [setsAttemptsToFive])]

/-- On #95, #96, #97, #99 or #111, unless the request is for emergency services or to move an existing emergency PDU session, the UE should set the registration attempt counter to 5. -/
abbrev shouldStopTrying : Rule (Step initialOddReject) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldStopTryingCases
  demands x := x.done = true
  respected := { facts := [(causeIs 95, true), (initialIsEmergency, false), (initialMovesEmergency, false)], deed := setsAttemptsToFive, done := true }
  broken := { facts := [(causeIs 95, true), (initialIsEmergency, false), (initialMovesEmergency, false)], deed := setsAttemptsToFive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldStopTrying.watch : Watch shouldStopTrying where read := fun es => onlyAbout (shouldStopTryingCases.flatMap (·.2.2)) (ueSteps initialOddReject .whole es)

def retriesAsConfiguredCases : List StepCase :=
  [([inHomeCountryOrSubscribed, retryConfigured], [initialForEmergencySession, emergencySession], [countsLayerFailure, abortsInitialProcedure]),
   ([inHomeCountryOrSubscribed, retryConfigured, layerCountBelow], [initialForEmergencySession, emergencySession], [timesT3511ByMin]),
   ([inHomeCountryOrSubscribed, retryConfigured, layerCountReached], [initialForEmergencySession, emergencySession], [timesT3502ByMax, setsAttemptsToFive])]

/-- With CustomLLFailureRetry5G configured, in a home or subscribed network and without emergency PDU session, held or asked for, the UE counts a failure to establish the RRC connection and aborts the procedure. It times T3511 with MinRetryTimer while the count is less than MaxMinRetry; when it is equal, it times T3502 with MaxRetryTimer and sets the registration attempt counter to 5. -/
abbrev retriesAsConfigured : Rule (Step initialNoRrc) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase retriesAsConfiguredCases
  demands x := x.done = true
  respected := { facts := [(inHomeCountryOrSubscribed, true), (retryConfigured, true), (initialForEmergencySession, false), (emergencySession, false)], deed := countsLayerFailure, done := true }
  broken := { facts := [(inHomeCountryOrSubscribed, true), (retryConfigured, true), (initialForEmergencySession, false), (emergencySession, false)], deed := countsLayerFailure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retriesAsConfigured.watch : Watch retriesAsConfigured where read := fun es => onlyAbout (retriesAsConfiguredCases.flatMap (·.2.2)) (ueSteps initialNoRrc .whole es)

def abortsOnLayerFailureCases : List StepCase :=
  [([], [], [abortsInitialProcedure])]

/-- On a lower layer failure, or the release of the connection, before the answer, the UE aborts the initial registration. -/
abbrev abortsOnLayerFailure : Rule (Step initialLosesLayer) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase abortsOnLayerFailureCases
  demands x := x.done = true
  respected := { facts := [], deed := abortsInitialProcedure, done := true }
  broken := { facts := [], deed := abortsInitialProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsOnLayerFailure.watch : Watch abortsOnLayerFailure where read := fun es => onlyAbout (abortsOnLayerFailureCases.flatMap (·.2.2)) (ueSteps initialLosesLayer .whole es)

def countsFailureCases : List StepCase :=
  [([runsT3510Still], [], [stopsT3510Now]),
   ([], [failedByD1, initialIsEmergency, initialForEmergencySession, attemptsWereFive], [countsAttempt])]

/-- After a failed initial registration, the UE stops T3510 if it runs. But for case d1), an emergency registration or one of another type for an emergency PDU session, it increments the registration attempt counter unless it was at 5 already. -/
abbrev countsFailure : Rule (Step initialFailed) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase countsFailureCases
  demands x := x.done = true
  respected := { facts := [(runsT3510Still, true)], deed := stopsT3510Now, done := true }
  broken := { facts := [(runsT3510Still, true)], deed := stopsT3510Now, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsFailure.watch : Watch countsFailure where read := fun es => onlyAbout (countsFailureCases.flatMap (·.2.2)) (ueSteps initialFailed .whole es)

def countsNoFurtherCases : List StepCase :=
  [([attemptsWereFive], [], [countsAttempt])]

/-- After a failed initial registration, the UE does not increment a registration attempt counter that was already at 5. -/
abbrev countsNoFurther : Rule (Step initialFailed) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase countsNoFurtherCases
  demands x := x.done = false
  respected := { facts := [(attemptsWereFive, true)], deed := countsAttempt, done := false }
  broken := { facts := [(attemptsWereFive, true)], deed := countsAttempt, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsNoFurther.watch : Watch countsNoFurther where read := fun es => onlyAbout (countsNoFurtherCases.flatMap (·.2.2)) (ueSteps initialFailed .whole es)

def triesAgainSoonCases : List StepCase :=
  [([], [attemptsAtFive, initialIsEmergency], [startsT3511Now, enters attemptingRegistration])]

/-- After a failed initial registration that is not for emergency services, with the registration attempt counter below 5, the UE starts T3511 and enters 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION. -/
abbrev triesAgainSoon : Rule (Step initialFailed) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase triesAgainSoonCases
  demands x := x.done = true
  respected := { facts := [(attemptsAtFive, false), (initialIsEmergency, false)], deed := startsT3511Now, done := true }
  broken := { facts := [(attemptsAtFive, false), (initialIsEmergency, false)], deed := startsT3511Now, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triesAgainSoon.watch : Watch triesAgainSoon where read := fun es => onlyAbout (triesAgainSoonCases.flatMap (·.2.2)) (ueSteps initialFailed .whole es)

/-- The cases of `restartsAfterT3511`.
Differs: FiveG.Nas.startsAfterT3447Cases, the same cases for another rule; FiveG.Nas.startsAfterBarringCases, the same cases for another rule -/
def restartsAfterT3511Cases : List StepCase :=
  [([initialStillNeeded], [], [startsInitialProcedure])]

/-- When T3511 expires, the UE restarts the initial registration if it is still required. -/
abbrev restartsAfterT3511 : Rule (Step t3511OverInitial) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restartsAfterT3511Cases
  demands x := x.done = true
  respected := { facts := [(initialStillNeeded, true)], deed := startsInitialProcedure, done := true }
  broken := { facts := [(initialStillNeeded, true)], deed := startsInitialProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsAfterT3511.watch : Watch restartsAfterT3511 where read := fun es => onlyAbout (restartsAfterT3511Cases.flatMap (·.2.2)) (ueSteps t3511OverInitial .whole es)

def givesUpForNowCases : List StepCase :=
  [([attemptsAtFive], [], [deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, entersAttemptingMaySearch]),
   ([attemptsAtFive], [t3502IsZero], [startsT3502Now]),
   ([attemptsAtFive, t3502IsZero], [], [actsAsT3502Over]),
   ([attemptsAtFive], [samePlmnOnBoth], [deletes guti5g, deletes ngKsi, deletes equivalentPlmns, deletes equivalentSnpns])]

/-- With the registration attempt counter at 5, the UE deletes TAI list and last visited registered TAI, sets 5U2 NOT UPDATED, enters ATTEMPTING-REGISTRATION or PLMN-SEARCH and starts T3502, or does at once what its expiry asks if its value is zero. Unless it is registering or registered to the same PLMN over both accesses, it deletes 5G-GUTI, ngKSI and the lists of equivalent PLMNs and SNPNs too. -/
abbrev givesUpForNow : Rule (Step initialFailed) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesUpForNowCases
  demands x := x.done = true
  respected := { facts := [(attemptsAtFive, true)], deed := deletes taiList, done := true }
  broken := { facts := [(attemptsAtFive, true)], deed := deletes taiList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesUpForNow.watch : Watch givesUpForNow where read := fun es => onlyAbout (givesUpForNowCases.flatMap (·.2.2)) (ueSteps initialFailed .whole es)

def keepsForOtherAccessCases : List StepCase :=
  [([attemptsAtFive, samePlmnOnBoth], [], [deletes guti5g, deletes ngKsi, deletes equivalentPlmns, deletes equivalentSnpns]),
   ([attemptsAtFive, t3502IsZero], [], [startsT3502Now])]

/-- With the registration attempt counter at 5, a UE registering or registered to the same PLMN over both accesses does not delete 5G-GUTI, ngKSI and the lists of equivalent PLMNs and SNPNs; with a value of zero, T3502 is not started. -/
abbrev keepsForOtherAccess : Rule (Step initialFailed) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsForOtherAccessCases
  demands x := x.done = false
  respected := { facts := [(attemptsAtFive, true), (samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(attemptsAtFive, true), (samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsForOtherAccess.watch : Watch keepsForOtherAccess where read := fun es => onlyAbout (keepsForOtherAccessCases.flatMap (·.2.2)) (ueSteps initialFailed .whole es)

def turnsToEpcCases : List StepCase :=
  [([attemptsAtFive, singleRegistration, overOrdinaryNgran], [], [asAttachFailure epsStatus, asAttachFailure emmState, asAttachFailure guti4g, asAttachFailure epsTaiList, asAttachFailure epsLastTai, asAttachFailure equivalentPlmns, asAttachFailure eKsi, triesEutran]),
   ([attemptsAtFive, singleRegistration, overSatelliteNgran], [], [asSatelliteAttachFailure epsStatus, asSatelliteAttachFailure emmState, asSatelliteAttachFailure guti4g, asSatelliteAttachFailure epsTaiList, asSatelliteAttachFailure epsLastTai, asSatelliteAttachFailure equivalentPlmns, asSatelliteAttachFailure eKsi])]

/-- With the registration attempt counter at 5, in single-registration mode, the UE handles its EMM parameters as 24.301 says for a failed attach with its counter at 5, via satellite if this procedure was. Over non-satellite NG-RAN cells, it attempts to select E-UTRAN. -/
abbrev turnsToEpc : Rule (Step initialFailed) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase turnsToEpcCases
  demands x := x.done = true
  respected := { facts := [(attemptsAtFive, true), (singleRegistration, true), (overOrdinaryNgran, true)], deed := asAttachFailure epsStatus, done := true }
  broken := { facts := [(attemptsAtFive, true), (singleRegistration, true), (overOrdinaryNgran, true)], deed := asAttachFailure epsStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def turnsToEpc.watch : Watch turnsToEpc where read := fun es => onlyAbout (turnsToEpcCases.flatMap (·.2.2)) (ueSteps initialFailed .whole es)

def mayDisableForFailureCases : List StepCase :=
  [([attemptsAtFive, singleRegistration, overOrdinaryNgran], [], [disablesN1ForFailure]),
   ([attemptsAtFive, singleRegistration, overSatelliteNgran], [], [triesOtherRadio, disablesSatelliteForFailure])]

/-- With the registration attempt counter at 5, in single-registration mode, the UE may disable its N1 mode capability; if the procedure was via satellite NG-RAN access, it may instead select NG-RAN over non-satellite cells or E-UTRAN, and disable its satellite NG-RAN capability. -/
abbrev mayDisableForFailure : Rule (Step initialFailed) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDisableForFailureCases
  demands x := x.done = true
  respected := { facts := [(attemptsAtFive, true), (singleRegistration, true), (overOrdinaryNgran, true)], deed := disablesN1ForFailure, done := true }
  broken := { facts := [(attemptsAtFive, true), (singleRegistration, true), (overOrdinaryNgran, true)], deed := disablesN1ForFailure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDisableForFailure.watch : Watch mayDisableForFailure where read := fun es => onlyAbout (mayDisableForFailureCases.flatMap (·.2.2)) (ueSteps initialFailed .whole es)

def leavesDuringInitialCases : List StepCase :=
  [([], [], [abortsInitialProcedure, deregistersNow, givesSameIdentity])]

/-- If the UE has to de-register, it aborts the initial registration and performs the de-registration, with the UE identity of its REGISTRATION REQUEST. -/
abbrev leavesDuringInitial : Rule (Step initialMustLeave) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesDuringInitialCases
  demands x := x.done = true
  respected := { facts := [], deed := abortsInitialProcedure, done := true }
  broken := { facts := [], deed := abortsInitialProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesDuringInitial.watch : Watch leavesDuringInitial where read := fun es => onlyAbout (leavesDuringInitialCases.flatMap (·.2.2)) (ueSteps initialMustLeave .whole es)

def mayLeaveLocallyCases : List StepCase :=
  [([usimRemoved], [runsT3519], [leavesLocally])]

/-- If the USIM is removed and T3519 does not run, the UE may de-register locally. -/
abbrev mayLeaveLocally : Rule (Step initialMustLeave) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayLeaveLocallyCases
  demands x := x.done = true
  respected := { facts := [(usimRemoved, true), (runsT3519, false)], deed := leavesLocally, done := true }
  broken := { facts := [(usimRemoved, true), (runsT3519, false)], deed := leavesLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayLeaveLocally.watch : Watch mayLeaveLocally where read := fun es => onlyAbout (mayLeaveLocallyCases.flatMap (·.2.2)) (ueSteps initialMustLeave .whole es)

def prefersRegistrationCases : List StepCase :=
  [([], [], [abortsDeregistrationHere, progressesInitial])]

/-- On a DEREGISTRATION REQUEST of the network in 5GMM-REGISTERED-INITIATED, the de-registration is aborted and the initial registration goes on. -/
abbrev prefersRegistration : Rule (Step initialMeetsDeregistration) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase prefersRegistrationCases
  demands x := x.done = true
  respected := { facts := [], deed := abortsDeregistrationHere, done := true }
  broken := { facts := [], deed := abortsDeregistrationHere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prefersRegistration.watch : Watch prefersRegistration where read := fun es => onlyAbout (prefersRegistrationCases.flatMap (·.2.2)) (ueSteps initialMeetsDeregistration .whole es)

def followsTaiChangeCases : List StepCase :=
  [([], [gotAcceptAlready], [abortsInitialProcedure, restartsInitialAtOnce]),
   ([gotAcceptAlready, inTaiList], [], [sendsCompleteStill]),
   ([gotAcceptAlready], [inTaiList], [abortsInitialProcedure, startsMobilityInstead]),
   ([gotGutiInInitial], [], [usesAllocatedGuti])]

/-- If the current TAI changes, the UE aborts the initial registration and initiates it again at once. If it changes between the REGISTRATION ACCEPT and a REGISTRATION COMPLETE to be sent, the UE sends this message in a tracking area of its TAI list, and otherwise aborts and initiates the registration for mobility registration update. It uses a 5G-GUTI allocated meanwhile. -/
abbrev followsTaiChange : Rule (Step taiChangesInInitial) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase followsTaiChangeCases
  demands x := x.done = true
  respected := { facts := [(gotAcceptAlready, false)], deed := abortsInitialProcedure, done := true }
  broken := { facts := [(gotAcceptAlready, false)], deed := abortsInitialProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def followsTaiChange.watch : Watch followsTaiChange where read := fun es => onlyAbout (followsTaiChangeCases.flatMap (·.2.2)) (ueSteps taiChangesInInitial .whole es)

def repeatsCompleteCases : List StepCase :=
  [([inTaiList], [], [sendsCompleteStill]),
   ([], [inTaiList], [abortsInitialProcedure, startsMobilityInstead])]

/-- If the REGISTRATION COMPLETE could not be sent and the current TAI changed, the UE sends it again in a tracking area of its TAI list, and otherwise aborts and initiates the registration for mobility registration update. -/
abbrev repeatsComplete : Rule (Step completeNotSent) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase repeatsCompleteCases
  demands x := x.done = true
  respected := { facts := [(inTaiList, true)], deed := sendsCompleteStill, done := true }
  broken := { facts := [(inTaiList, true)], deed := sendsCompleteStill, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatsComplete.watch : Watch repeatsComplete where read := fun es => onlyAbout (repeatsCompleteCases.flatMap (·.2.2)) (ueSteps completeNotSent .whole es)

def repeatsRequestCases : List StepCase :=
  [([], [], [abortsInitialProcedure, restartsInitialAtOnce])]

/-- If the REGISTRATION REQUEST could not be sent, the UE aborts the initial registration and initiates it again at once. -/
abbrev repeatsRequest : Rule (Step requestNotSent) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase repeatsRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := abortsInitialProcedure, done := true }
  broken := { facts := [], deed := abortsInitialProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatsRequest.watch : Watch repeatsRequest where read := fun es => onlyAbout (repeatsRequestCases.flatMap (·.2.2)) (ueSteps requestNotSent .whole es)

def leavesLocalizedSnpnCases : List StepCase :=
  [([], [initialIsEmergency, initialMovesEmergency], [resets registrationCounter, stopsT3510Now, abortsInitialProcedure, releasesNasHere, entersLimitedOrSnpnSearch])]

/-- If access for localized services ends, unless the request is for emergency services or to move an existing emergency PDU session, the UE resets the registration attempt counter, stops T3510, aborts the procedure, releases locally the NAS signalling connection and enters LIMITED-SERVICE or PLMN-SEARCH for an SNPN selection. -/
abbrev leavesLocalizedSnpn : Rule (Step localizedEnds) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesLocalizedSnpnCases
  demands x := x.done = true
  respected := { facts := [(initialIsEmergency, false), (initialMovesEmergency, false)], deed := resets registrationCounter, done := true }
  broken := { facts := [(initialIsEmergency, false), (initialMovesEmergency, false)], deed := resets registrationCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesLocalizedSnpn.watch : Watch leavesLocalizedSnpn where read := fun es => onlyAbout (leavesLocalizedSnpnCases.flatMap (·.2.2)) (ueSteps localizedEnds .whole es)

end FiveG.Nas
