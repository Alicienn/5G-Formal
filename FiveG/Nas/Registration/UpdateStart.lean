import FiveG.Nas.Registration.Vocabulary

/-! when the registration for mobility and periodic registration update starts, its type, and the work of the network before the answer (24.501 5.5.1.3.1, 5.5.1.3.2, 5.5.1.3.3) -/
namespace FiveG.Nas

def maySkipAuthenticationForSessionCases : List StepCase :=
  [([forUpdate, onlyEmergencyPdu], [], [skipsToSecurityControl])]

/-- An AMF configured so may skip the authentication in the update of a UE with only an emergency PDU session, even without a security context, and go straight to the security mode control. -/
abbrev maySkipAuthenticationForSession : Rule (Step considersCommonProcedures) where
  sources := [⟨"24.501", "5.5.1.3.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase maySkipAuthenticationForSessionCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (onlyEmergencyPdu, true)], deed := skipsToSecurityControl, done := true }
  broken := { facts := [(forUpdate, true), (onlyEmergencyPdu, true)], deed := skipsToSecurityControl, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySkipAuthenticationForSession.watch : Watch maySkipAuthenticationForSession where read := fun es => onlyAbout (maySkipAuthenticationForSessionCases.flatMap (·.2.2)) (networkSteps considersCommonProcedures .whole es)

def noAuthenticationInSharedCellCases : List StepCase :=
  [([forUpdate, movedWhileConnected, sharedTargetCell, gutiOfOtherPlmnGiven], [], [authenticatesBeforeCompletion]),
   ([forUpdate, movedWhileConnected, sharedTargetCell, mappedGutiOfOtherPlmnAlone], [], [authenticatesBeforeCompletion])]

/-- After a handover or inter-system change to N1 mode in 5GMM-CONNECTED mode into a shared network cell, when the 5G-GUTI given belongs to a PLMN other than the one selected in the target cell, the AMF does not authenticate the UE before the update is completed. -/
abbrev noAuthenticationInSharedCell : Rule (Step considersCommonProcedures) where
  sources := [⟨"24.501", "5.5.1.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noAuthenticationInSharedCellCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (movedWhileConnected, true), (sharedTargetCell, true), (gutiOfOtherPlmnGiven, true)], deed := authenticatesBeforeCompletion, done := false }
  broken := { facts := [(forUpdate, true), (movedWhileConnected, true), (sharedTargetCell, true), (gutiOfOtherPlmnGiven, true)], deed := authenticatesBeforeCompletion, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAuthenticationInSharedCell.watch : Watch noAuthenticationInSharedCell where read := fun es => onlyAbout (noAuthenticationInSharedCellCases.flatMap (·.2.2)) (networkSteps considersCommonProcedures .whole es)

def startsUpdateWhenNeededCases : List StepCase :=
  [([taiNotInList], [], [startsUpdate]),
   ([t3512ExpiredIdle], [registeredForEmergency], [startsUpdate]),
   ([toldToRegister], [], [startsUpdate]),
   ([reachedInAttempting], [], [startsUpdate]),
   ([fromS1AfterAttachOrTau], [], [startsUpdate]),
   ([rrcFailureNoSignalling], [], [startsUpdate]),
   ([changedCapability], [], [startsUpdate]),
   ([usageSettingChanged], [], [startsUpdate]),
   ([changesSlices], [], [startsUpdate]),
   ([changesDrx], [], [startsUpdate]),
   ([emergencyInAttempting], [], [startsUpdate]),
   ([smsNeedChanges], [], [startsUpdate]),
   ([sessionsReleasedLocally], [], [startsUpdate]),
   ([radioChangedIdle], [], [startsUpdate]),
   ([fallbackNoSignalling], [], [startsUpdate]),
   ([needsNewLadn], [], [startsUpdate]),
   ([micoOrTimersChange], [], [startsUpdate]),
   ([inactiveInEquivalentPlmn], [], [startsUpdate]),
   ([restrictedByCause28], [], [startsUpdate]),
   ([edrxChange], [], [startsUpdate]),
   ([srvccDataChanged], [], [startsUpdate]),
   ([newSlicesInAttempting], [], [startsUpdate]),
   ([capabilityIdsDeleted], [nbN1], [startsUpdate]),
   ([rejectedElsewhere], [], [startsUpdate]),
   ([cagSelectionMismatch], [], [startsUpdate]),
   ([assistanceChange], [], [startsUpdate]),
   ([changesDrxNb], [], [startsUpdate]),
   ([inactiveNewRatCell], [], [startsUpdate]),
   ([backAfterNotification], [], [startsUpdate]),
   ([needsDisasterUpdate], [], [startsUpdate]),
   ([needsUasRegistration], [], [startsUpdate]),
   ([needsNewGuti], [registeredForEmergency], [startsUpdate]),
   ([liftsPagingRestriction], [], [startsUpdate]),
   ([ciotPreferenceChanged], [], [startsUpdate]),
   ([pendingFindsCell], [], [startsUpdate]),
   ([disasterEmergencyRequest], [], [startsUpdate]),
   ([unavailabilityToGive, enoughTimeBeforeUnavailability], [], [startsUpdate]),
   ([endsUnavailability], [], [startsUpdate]),
   ([ranTimingInAttempting], [], [startsUpdate]),
   ([pathSwitchNeeded], [], [startsUpdate]),
   ([partialSliceMove], [], [startsUpdate]),
   ([needsCipheringKeys], [], [startsUpdate])]

/-- In 5GMM-REGISTERED, the UE initiates the registration for mobility and periodic registration update in each case of the list a) to zq) of 5.5.1.3.2; for zm1), when it judges that there is time to complete it before the unavailability. -/
abbrev startsUpdateWhenNeeded : Rule (Step updateCaseMet) where
  sources := [⟨"24.501", "5.5.1.3.1"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsUpdateWhenNeededCases
  demands x := x.done = true
  respected := { facts := [(taiNotInList, true)], deed := startsUpdate, done := true }
  broken := { facts := [(taiNotInList, true)], deed := startsUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsUpdateWhenNeeded.watch : Watch startsUpdateWhenNeeded where read := fun es => onlyAbout (startsUpdateWhenNeededCases.flatMap (·.2.2)) (ueSteps updateCaseMet .whole es)

def periodicOnlyOver3gppCases : List StepCase :=
  [([], [], [startsPeriodicOverNon3gpp])]

/-- The periodic registration update is never performed over non-3GPP access. -/
abbrev periodicOnlyOver3gpp : Rule (Step updateCaseMet) where
  sources := [⟨"24.501", "5.5.1.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase periodicOnlyOver3gppCases
  demands x := x.done = false
  respected := { facts := [], deed := startsPeriodicOverNon3gpp, done := false }
  broken := { facts := [], deed := startsPeriodicOverNon3gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicOnlyOver3gpp.watch : Watch periodicOnlyOver3gpp where read := fun es => onlyAbout (periodicOnlyOver3gppCases.flatMap (·.2.2)) (ueSteps updateCaseMet .whole es)

def shouldWaitForTimeCases : List StepCase :=
  [([unavailabilityToGive], [enoughTimeBeforeUnavailability, taiNotInList, t3512ExpiredIdle, toldToRegister, reachedInAttempting, fromS1AfterAttachOrTau, rrcFailureNoSignalling, changedCapability, usageSettingChanged, changesSlices, changesDrx, emergencyInAttempting, smsNeedChanges, sessionsReleasedLocally, radioChangedIdle, fallbackNoSignalling, needsNewLadn, micoOrTimersChange, inactiveInEquivalentPlmn, restrictedByCause28, edrxChange, srvccDataChanged, newSlicesInAttempting, capabilityIdsDeleted, rejectedElsewhere, cagSelectionMismatch, assistanceChange, changesDrxNb, inactiveNewRatCell, backAfterNotification, needsDisasterUpdate, needsUasRegistration, needsNewGuti, liftsPagingRestriction, ciotPreferenceChanged, pendingFindsCell, disasterEmergencyRequest, endsUnavailability, ranTimingInAttempting, pathSwitchNeeded, partialSliceMove, needsCipheringKeys], [startsUpdate])]

/-- When zm1) is its only case, the UE should not initiate the update when it cannot judge that there is time to complete it before the unavailability period. -/
abbrev shouldWaitForTime : Rule (Step updateCaseMet) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldWaitForTimeCases
  demands x := x.done = false
  respected := { facts := [(unavailabilityToGive, true), (enoughTimeBeforeUnavailability, false), (taiNotInList, false), (t3512ExpiredIdle, false), (toldToRegister, false), (reachedInAttempting, false), (fromS1AfterAttachOrTau, false), (rrcFailureNoSignalling, false), (changedCapability, false), (usageSettingChanged, false), (changesSlices, false), (changesDrx, false), (emergencyInAttempting, false), (smsNeedChanges, false), (sessionsReleasedLocally, false), (radioChangedIdle, false), (fallbackNoSignalling, false), (needsNewLadn, false), (micoOrTimersChange, false), (inactiveInEquivalentPlmn, false), (restrictedByCause28, false), (edrxChange, false), (srvccDataChanged, false), (newSlicesInAttempting, false), (capabilityIdsDeleted, false), (rejectedElsewhere, false), (cagSelectionMismatch, false), (assistanceChange, false), (changesDrxNb, false), (inactiveNewRatCell, false), (backAfterNotification, false), (needsDisasterUpdate, false), (needsUasRegistration, false), (needsNewGuti, false), (liftsPagingRestriction, false), (ciotPreferenceChanged, false), (pendingFindsCell, false), (disasterEmergencyRequest, false), (endsUnavailability, false), (ranTimingInAttempting, false), (pathSwitchNeeded, false), (partialSliceMove, false), (needsCipheringKeys, false)], deed := startsUpdate, done := false }
  broken := { facts := [(unavailabilityToGive, true), (enoughTimeBeforeUnavailability, false), (taiNotInList, false), (t3512ExpiredIdle, false), (toldToRegister, false), (reachedInAttempting, false), (fromS1AfterAttachOrTau, false), (rrcFailureNoSignalling, false), (changedCapability, false), (usageSettingChanged, false), (changesSlices, false), (changesDrx, false), (emergencyInAttempting, false), (smsNeedChanges, false), (sessionsReleasedLocally, false), (radioChangedIdle, false), (fallbackNoSignalling, false), (needsNewLadn, false), (micoOrTimersChange, false), (inactiveInEquivalentPlmn, false), (restrictedByCause28, false), (edrxChange, false), (srvccDataChanged, false), (newSlicesInAttempting, false), (capabilityIdsDeleted, false), (rejectedElsewhere, false), (cagSelectionMismatch, false), (assistanceChange, false), (changesDrxNb, false), (inactiveNewRatCell, false), (backAfterNotification, false), (needsDisasterUpdate, false), (needsUasRegistration, false), (needsNewGuti, false), (liftsPagingRestriction, false), (ciotPreferenceChanged, false), (pendingFindsCell, false), (disasterEmergencyRequest, false), (endsUnavailability, false), (ranTimingInAttempting, false), (pathSwitchNeeded, false), (partialSliceMove, false), (needsCipheringKeys, false)], deed := startsUpdate, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldWaitForTime.watch : Watch shouldWaitForTime where read := fun es => onlyAbout (shouldWaitForTimeCases.flatMap (·.2.2)) (ueSteps updateCaseMet .whole es)

end FiveG.Nas
