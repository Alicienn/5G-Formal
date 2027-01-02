import FiveG.Nas.General.Vocabulary

/-! Network slice replacement, time validity, usage control, NS-AoS and partial slices (24.501 4.6.2.7 to 4.6.2.11) -/
namespace FiveG.Nas

def replacesSliceAsListedCases : List StepCase :=
  [([bothSupportReplacement, altMissingAllowed], [], [givesAltInAllowed]),
   ([bothSupportReplacement, altMissingConfigured], [], [givesAltInConfigured]),
   ([bothSupportReplacement, altMissingNsag], [], [givesAltInNsag]),
   ([bothSupportReplacement], [mappedGivenAtAll], [givesAltMapping]),
   ([bothSupportReplacement, mappedGivenAtAll, replacedIsVisited], [], [givesAltMapping]),
   ([bothSupportReplacement, mappedGivenAtAll, replacedIsHome], [], [givesAltMapping])]

/-- When both support network slice replacement and an allowed or partially allowed S-NSSAI is to be replaced, the AMF gives the alternative S-NSSAI in the allowed or partially allowed NSSAI, the configured NSSAI and, if the UE supports NSAG, the NSAG information, where missing, and the alternative NSSAI with the mapping between the S-NSSAI to be replaced (a serving network S-NSSAI, or the mapped HPLMN one when mapped S-NSSAIs are given) and its alternative. -/
abbrev replacesSliceAsListed : Rule (Step nwReplacesSlice) where
  sources := [⟨"24.501", "4.6.2.7"⟩, ⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase replacesSliceAsListedCases
  demands x := x.done = true
  respected := { facts := [(bothSupportReplacement, true), (altMissingAllowed, true)], deed := givesAltInAllowed, done := true }
  broken := { facts := [(bothSupportReplacement, true), (altMissingAllowed, true)], deed := givesAltInAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacesSliceAsListed.watch : Watch replacesSliceAsListed where read := fun es => onlyAbout (replacesSliceAsListedCases.flatMap (·.2.2)) (networkSteps nwReplacesSlice .whole es)

def altNssaaFirstCases : List StepCase :=
  [([altNeedsNssaa], [], [altFromSubscription]),
   ([altNeedsNssaa], [altNssaaDone], [nssaaForAlt])]

/-- An alternative S-NSSAI subject to NSSAA is part of the subscribed S-NSSAIs, and the AMF performs NSSAA for it. -/
abbrev altNssaaFirst : Rule (Step nwReplacesSlice) where
  sources := [⟨"24.501", "4.6.2.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase altNssaaFirstCases
  demands x := x.done = true
  respected := { facts := [(altNeedsNssaa, true)], deed := altFromSubscription, done := true }
  broken := { facts := [(altNeedsNssaa, true)], deed := altFromSubscription, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def altNssaaFirst.watch : Watch altNssaaFirst where read := fun es => onlyAbout (altNssaaFirstCases.flatMap (·.2.2)) (networkSteps nwReplacesSlice .whole es)

def noReplacementBeforeNssaaCases : List StepCase :=
  [([altNeedsNssaa], [altNssaaDone], [replacesBeforeNssaa]),
   ([reNssaaOnReplaced], [], [replacesBeforeReNssaa])]

/-- No replacement before NSSAA of the alternative S-NSSAI succeeded, nor before an ongoing re-NSSAA of the S-NSSAI to be replaced succeeded. -/
abbrev noReplacementBeforeNssaa : Rule (Step nwReplacesSlice) where
  sources := [⟨"24.501", "4.6.2.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noReplacementBeforeNssaaCases
  demands x := x.done = false
  respected := { facts := [(altNeedsNssaa, true), (altNssaaDone, false)], deed := replacesBeforeNssaa, done := false }
  broken := { facts := [(altNeedsNssaa, true), (altNssaaDone, false)], deed := replacesBeforeNssaa, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReplacementBeforeNssaa.watch : Watch noReplacementBeforeNssaa where read := fun es => onlyAbout (noReplacementBeforeNssaaCases.flatMap (·.2.2)) (networkSteps nwReplacesSlice .whole es)

def keepsReNssaaCases : List StepCase :=
  [([reNssaaOnReplaced], [], [continuesReNssaa])]

/-- An ongoing re-NSSAA of the S-NSSAI to be replaced goes on. -/
abbrev keepsReNssaa : Rule (Step nwReplacesSlice) where
  sources := [⟨"24.501", "4.6.2.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase keepsReNssaaCases
  demands x := x.done = true
  respected := { facts := [(reNssaaOnReplaced, true)], deed := continuesReNssaa, done := true }
  broken := { facts := [(reNssaaOnReplaced, true)], deed := continuesReNssaa, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsReNssaa.watch : Watch keepsReNssaa where read := fun es => onlyAbout (keepsReNssaaCases.flatMap (·.2.2)) (networkSteps nwReplacesSlice .whole es)

def verifiesAltRequestedCases : List StepCase :=
  [([], [], [checksAltAgainstStored])]

/-- The AMF verifies requested alternative S-NSSAIs that are not subscribed against the stored alternative NSSAI. -/
abbrev verifiesAltRequested : Rule (Step nwGetsAltRequested) where
  sources := [⟨"24.501", "4.6.2.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase verifiesAltRequestedCases
  demands x := x.done = true
  respected := { facts := [], deed := checksAltAgainstStored, done := true }
  broken := { facts := [], deed := checksAltAgainstStored, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verifiesAltRequested.watch : Watch verifiesAltRequested where read := fun es => onlyAbout (verifiesAltRequestedCases.flatMap (·.2.2)) (networkSteps nwGetsAltRequested .whole es)

def updatesAltWhenBackCases : List StepCase :=
  [([someReplacedBack], [allReplacedBack], [givesAltWithoutPair]),
   ([allReplacedBack], [], [givesEmptyAlt]),
   ([altGoneReplacedNot], [], [givesAltWithoutPair]),
   ([someReplacedBack, altNotSubscribed], [], [givesAllowedWithoutAlt]),
   ([someReplacedBack, altNotSubscribed, altNotOnOtherAccess], [], [givesConfiguredWithoutAlt])]

/-- When replaced S-NSSAIs are available again, the AMF gives the alternative NSSAI without them and their alternatives, or of zero length when all are; when the alternative is unavailable while the replaced one is not yet back, it gives the alternative NSSAI without the pair; when a replaced S-NSSAI is back and its alternative is not subscribed, it gives the allowed or partially allowed NSSAI without the alternative, and the configured NSSAI without it if the other access does not allow it. -/
abbrev updatesAltWhenBack : Rule (Step nwReplacedBack) where
  sources := [⟨"24.501", "4.6.2.7"⟩, ⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase updatesAltWhenBackCases
  demands x := x.done = true
  respected := { facts := [(someReplacedBack, true), (allReplacedBack, false)], deed := givesAltWithoutPair, done := true }
  broken := { facts := [(someReplacedBack, true), (allReplacedBack, false)], deed := givesAltWithoutPair, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesAltWhenBack.watch : Watch updatesAltWhenBack where read := fun es => onlyAbout (updatesAltWhenBackCases.flatMap (·.2.2)) (networkSteps nwReplacedBack .whole es)

def dropsAltOnRemovalCases : List StepCase :=
  [([altNotSubscribed], [], [givesAllowedWithoutAlt])]

/-- When the replaced S-NSSAI leaves the allowed or partially allowed NSSAI and its alternative is not subscribed, the AMF gives the allowed or partially allowed NSSAI without the alternative over the current access. -/
abbrev dropsAltOnRemoval : Rule (Step nwReplacedRemoved) where
  sources := [⟨"24.501", "4.6.2.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase dropsAltOnRemovalCases
  demands x := x.done = true
  respected := { facts := [(altNotSubscribed, true)], deed := givesAllowedWithoutAlt, done := true }
  broken := { facts := [(altNotSubscribed, true)], deed := givesAllowedWithoutAlt, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsAltOnRemoval.watch : Watch dropsAltOnRemoval where read := fun es => onlyAbout (dropsAltOnRemovalCases.flatMap (·.2.2)) (networkSteps nwReplacedRemoved .whole es)

def mayDropAltFromConfiguredCases : List StepCase :=
  [([altNotSubscribed, altNotOnOtherAccess], [], [givesConfiguredWithoutAlt])]

/-- It may also give the configured NSSAI without the alternative if the other access does not allow it. -/
abbrev mayDropAltFromConfigured : Rule (Step nwReplacedRemoved) where
  sources := [⟨"24.501", "4.6.2.7"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayDropAltFromConfiguredCases
  demands x := x.done = true
  respected := { facts := [(altNotSubscribed, true), (altNotOnOtherAccess, true)], deed := givesConfiguredWithoutAlt, done := true }
  broken := { facts := [(altNotSubscribed, true), (altNotOnOtherAccess, true)], deed := givesConfiguredWithoutAlt, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDropAltFromConfigured.watch : Watch mayDropAltFromConfigured where read := fun es => onlyAbout (mayDropAltFromConfiguredCases.flatMap (·.2.2)) (networkSteps nwReplacedRemoved .whole es)

def dropsReplacedOutsideAosCases : List StepCase :=
  [([], [], [givesAllowedWithoutReplaced])]

/-- Outside the NS-AoS of the replaced S-NSSAI but inside that of the alternative, the AMF gives the allowed and partially allowed NSSAI without the replaced S-NSSAI. -/
abbrev dropsReplacedOutsideAos : Rule (Step nwUeLeavesReplacedAos) where
  sources := [⟨"24.501", "4.6.2.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase dropsReplacedOutsideAosCases
  demands x := x.done = true
  respected := { facts := [], deed := givesAllowedWithoutReplaced, done := true }
  broken := { facts := [], deed := givesAllowedWithoutReplaced, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsReplacedOutsideAos.watch : Watch dropsReplacedOutsideAos where read := fun es => onlyAbout (dropsReplacedOutsideAosCases.flatMap (·.2.2)) (networkSteps nwUeLeavesReplacedAos .whole es)

def mayNsacOnReplacementCases : List StepCase :=
  [([], [], [nsacOnReplacement])]

/-- By local configuration, the SMF may perform NSAC for the replaced S-NSSAI, the alternative or both. -/
abbrev mayNsacOnReplacement : Rule (Step smfMeetsReplacement) where
  sources := [⟨"24.501", "4.6.2.7"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayNsacOnReplacementCases
  demands x := x.done = true
  respected := { facts := [], deed := nsacOnReplacement, done := true }
  broken := { facts := [], deed := nsacOnReplacement, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayNsacOnReplacement.watch : Watch mayNsacOnReplacement where read := fun es => onlyAbout (mayNsacOnReplacementCases.flatMap (·.2.2)) (networkSteps smfMeetsReplacement .whole es)

def usesTimeValidityCases : List StepCase :=
  [([timeSaysUnavailable], [], [dropsTimedFromAllowed]),
   ([timeSaysUnavailable], [], [deletesTimedAltEntry]),
   ([timeSaysUnavailable, timeSaysNeverAgain], [], [dropsTimedFromConfigured])]

/-- When time validity information says that an S-NSSAI is not available, the UE removes it from the stored allowed and partially allowed NSSAI and deletes its entry of the alternative NSSAI; when it will not come back, it removes it from the configured NSSAI too. -/
abbrev usesTimeValidity : Rule (Step ueReadsTimeValidity) where
  sources := [⟨"24.501", "4.6.2.8"⟩, ⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usesTimeValidityCases
  demands x := x.done = true
  respected := { facts := [(timeSaysUnavailable, true)], deed := dropsTimedFromAllowed, done := true }
  broken := { facts := [(timeSaysUnavailable, true)], deed := dropsTimedFromAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesTimeValidity.watch : Watch usesTimeValidity where read := fun es => onlyAbout (usesTimeValidityCases.flatMap (·.2.2)) (ueSteps ueReadsTimeValidity .whole es)

def noTimedRequestCases : List StepCase :=
  [([timeSaysUnavailable], [], [requestsTimedSlice])]

/-- The UE does not request an S-NSSAI that its time validity information says is not available. -/
abbrev noTimedRequest : Rule (Step ueReadsTimeValidity) where
  sources := [⟨"24.501", "4.6.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noTimedRequestCases
  demands x := x.done = false
  respected := { facts := [(timeSaysUnavailable, true)], deed := requestsTimedSlice, done := false }
  broken := { facts := [(timeSaysUnavailable, true)], deed := requestsTimedSlice, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTimedRequest.watch : Watch noTimedRequest where read := fun es => onlyAbout (noTimedRequestCases.flatMap (·.2.2)) (ueSteps ueReadsTimeValidity .whole es)

def mayRequestTimedCases : List StepCase :=
  [([timeSaysAvailable], [timeSaysUnavailable], [requestsTimedSlice])]

/-- The UE may request an S-NSSAI that its time validity information says is available. -/
abbrev mayRequestTimed : Rule (Step ueReadsTimeValidity) where
  sources := [⟨"24.501", "4.6.2.8"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRequestTimedCases
  demands x := x.done = true
  respected := { facts := [(timeSaysAvailable, true), (timeSaysUnavailable, false)], deed := requestsTimedSlice, done := true }
  broken := { facts := [(timeSaysAvailable, true), (timeSaysUnavailable, false)], deed := requestsTimedSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRequestTimed.watch : Watch mayRequestTimed where read := fun es => onlyAbout (mayRequestTimedCases.flatMap (·.2.2)) (ueSteps ueReadsTimeValidity .whole es)

def handlesUnavailableSliceCases : List StepCase :=
  [([inRequested, saidTimeValidity, willReturn], [], [configuredWithTimed]),
   ([inRequested, saidTimeValidity], [willReturn], [configuredWithoutTimed]),
   ([inRequested], [saidTimeValidity], [rejectsTimedForArea]),
   ([inUesAllowed, saidTimeValidity], [], [dropsTimedLocally]),
   ([inUesAllowed], [saidTimeValidity], [commandsTimedRejected])]

/-- For an S-NSSAI unavailable by its time validity: requested by a UE supporting time validity, the AMF gives a configured NSSAI with it and its time validity if it will come back, else without it; requested by another UE, it rejects it for the current registration area. Allowed to a UE supporting time validity, the AMF removes it locally with its alternative NSSAI entry; allowed to another UE, it removes it and rejects it for the registration area in a CONFIGURATION UPDATE COMMAND. -/
abbrev handlesUnavailableSlice : Rule (Step nwMeetsUnavailableSlice) where
  sources := [⟨"24.501", "4.6.2.8"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase handlesUnavailableSliceCases
  demands x := x.done = true
  respected := { facts := [(inRequested, true), (saidTimeValidity, true), (willReturn, true)], deed := configuredWithTimed, done := true }
  broken := { facts := [(inRequested, true), (saidTimeValidity, true), (willReturn, true)], deed := configuredWithTimed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesUnavailableSlice.watch : Watch handlesUnavailableSlice where read := fun es => onlyAbout (handlesUnavailableSliceCases.flatMap (·.2.2)) (networkSteps nwMeetsUnavailableSlice .whole es)

def restoresTimedSliceCases : List StepCase :=
  [([subscribedSlice], [saidTimeValidity], [commandsTimedAllowed])]

/-- When the S-NSSAI is available again, the AMF gives a subscribed UE not supporting time validity the allowed or partially allowed NSSAI with it, in a CONFIGURATION UPDATE COMMAND. -/
abbrev restoresTimedSlice : Rule (Step nwSliceBackInTime) where
  sources := [⟨"24.501", "4.6.2.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase restoresTimedSliceCases
  demands x := x.done = true
  respected := { facts := [(subscribedSlice, true), (saidTimeValidity, false)], deed := commandsTimedAllowed, done := true }
  broken := { facts := [(subscribedSlice, true), (saidTimeValidity, false)], deed := commandsTimedAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restoresTimedSlice.watch : Watch restoresTimedSlice where read := fun es => onlyAbout (restoresTimedSliceCases.flatMap (·.2.2)) (networkSteps nwSliceBackInTime .whole es)

def mayUpdateTimeValidityCases : List StepCase :=
  [([saidTimeValidity], [], [commandsNewTimeValidity])]

/-- The AMF may give changed time validity information in a CONFIGURATION UPDATE COMMAND. -/
abbrev mayUpdateTimeValidity : Rule (Step nwTimeValidityChanges) where
  sources := [⟨"24.501", "4.6.2.8"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayUpdateTimeValidityCases
  demands x := x.done = true
  respected := { facts := [(saidTimeValidity, true)], deed := commandsNewTimeValidity, done := true }
  broken := { facts := [(saidTimeValidity, true)], deed := commandsNewTimeValidity, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUpdateTimeValidity.watch : Watch mayUpdateTimeValidity where read := fun es => onlyAbout (mayUpdateTimeValidityCases.flatMap (·.2.2)) (networkSteps nwTimeValidityChanges .whole es)

def timeValidityScopeCases : List StepCase :=
  [([], [], [timeValidityWholeNetwork])]

/-- Time validity information applies to the current PLMN or SNPN whatever the access. -/
abbrev timeValidityScope : Rule (Step ueAppliesTimeValidity) where
  sources := [⟨"24.501", "4.6.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase timeValidityScopeCases
  demands x := x.done = true
  respected := { facts := [], deed := timeValidityWholeNetwork, done := true }
  broken := { facts := [], deed := timeValidityWholeNetwork, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeValidityScope.watch : Watch timeValidityScope where read := fun es => onlyAbout (timeValidityScopeCases.flatMap (·.2.2)) (ueSteps ueAppliesTimeValidity .whole es)

def startsSliceInactivityCases : List StepCase :=
  [([usageControlOn], [], [startsInactivityTimer])]

/-- In the AMF, and in the UE for an S-NSSAI with a stored timer value, the slice deregistration inactivity timer starts with the stored value when an S-NSSAI is left without established PDU session, MA PDU sessions included, on an access. -/
abbrev startsSliceInactivity : Rule (Step sliceInactivityStarts) where
  sources := [⟨"24.501", "4.6.2.9"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase startsSliceInactivityCases
  demands x := x.done = true
  respected := { facts := [(usageControlOn, true)], deed := startsInactivityTimer, done := true }
  broken := { facts := [(usageControlOn, true)], deed := startsInactivityTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsSliceInactivity.watch : Watch startsSliceInactivity where read := fun es => onlyAbout (startsSliceInactivityCases.flatMap (·.2.2)) (ueSteps sliceInactivityStarts .whole es ++ networkSteps sliceInactivityStarts .whole es)

def stopsSliceInactivityCases : List StepCase :=
  [([inactivityRuns], [], [stopsInactivityTimer])]

/-- In both, it stops and resets when a PDU session of the S-NSSAI is established on the access, when the S-NSSAI leaves the allowed or partially allowed NSSAI, or when the UE enters 5GMM-DEREGISTERED. -/
abbrev stopsSliceInactivity : Rule (Step sliceSessionComes) where
  sources := [⟨"24.501", "4.6.2.9"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase stopsSliceInactivityCases
  demands x := x.done = true
  respected := { facts := [(inactivityRuns, true)], deed := stopsInactivityTimer, done := true }
  broken := { facts := [(inactivityRuns, true)], deed := stopsInactivityTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsSliceInactivity.watch : Watch stopsSliceInactivity where read := fun es => onlyAbout (stopsSliceInactivityCases.flatMap (·.2.2)) (ueSteps sliceSessionComes .whole es ++ networkSteps sliceSessionComes .whole es)

def takesInactivityValueCases : List StepCase :=
  [([valueIsZero, inactivityRuns], [], [stopsInactivityTimer]),
   ([], [], [updatesInactivityValue])]

/-- The UE stops the timer when the value zero comes, and keeps the updated value. -/
abbrev takesInactivityValue : Rule (Step inactivityValueComes) where
  sources := [⟨"24.501", "4.6.2.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesInactivityValueCases
  demands x := x.done = true
  respected := { facts := [(valueIsZero, true), (inactivityRuns, true)], deed := stopsInactivityTimer, done := true }
  broken := { facts := [(valueIsZero, true), (inactivityRuns, true)], deed := stopsInactivityTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesInactivityValue.watch : Watch takesInactivityValue where read := fun es => onlyAbout (takesInactivityValueCases.flatMap (·.2.2)) (ueSteps inactivityValueComes .whole es)

def nwStopsOnZeroCases : List StepCase :=
  [([valueIsZero, inactivityRuns], [], [stopsInactivityTimer])]

/-- The AMF stops the timer of the S-NSSAI when it gives the value zero. -/
abbrev nwStopsOnZero : Rule (Step inactivityValueComes) where
  sources := [⟨"24.501", "4.6.2.9"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nwStopsOnZeroCases
  demands x := x.done = true
  respected := { facts := [(valueIsZero, true), (inactivityRuns, true)], deed := stopsInactivityTimer, done := true }
  broken := { facts := [(valueIsZero, true), (inactivityRuns, true)], deed := stopsInactivityTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwStopsOnZero.watch : Watch nwStopsOnZero where read := fun es => onlyAbout (nwStopsOnZeroCases.flatMap (·.2.2)) (networkSteps inactivityValueComes .whole es)

def updatesStoredInactivityCases : List StepCase :=
  [([], [], [updatesInactivityValue])]

/-- The AMF updates the stored value. -/
abbrev updatesStoredInactivity : Rule (Step nwInactivityValueChanges) where
  sources := [⟨"24.501", "4.6.2.9"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase updatesStoredInactivityCases
  demands x := x.done = true
  respected := { facts := [], deed := updatesInactivityValue, done := true }
  broken := { facts := [], deed := updatesInactivityValue, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesStoredInactivity.watch : Watch updatesStoredInactivity where read := fun es => onlyAbout (updatesStoredInactivityCases.flatMap (·.2.2)) (networkSteps nwInactivityValueChanges .whole es)

def mayGiveInactivityValueCases : List StepCase :=
  [([], [], [givesNewInactivityValue])]

/-- The AMF may give the updated value to the UE. -/
abbrev mayGiveInactivityValue : Rule (Step nwInactivityValueChanges) where
  sources := [⟨"24.501", "4.6.2.9"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveInactivityValueCases
  demands x := x.done = true
  respected := { facts := [], deed := givesNewInactivityValue, done := true }
  broken := { facts := [], deed := givesNewInactivityValue, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveInactivityValue.watch : Watch mayGiveInactivityValue where read := fun es => onlyAbout (mayGiveInactivityValueCases.flatMap (·.2.2)) (networkSteps nwInactivityValueChanges .whole es)

def mayGiveOnDemandCases : List StepCase :=
  [([saidUsageControl], [], [givesOnDemand])]

/-- The AMF may give an on-demand NSSAI to a UE that supports network slice usage control. -/
abbrev mayGiveOnDemand : Rule (Step nwOffersOnDemand) where
  sources := [⟨"24.501", "4.6.2.9"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveOnDemandCases
  demands x := x.done = true
  respected := { facts := [(saidUsageControl, true)], deed := givesOnDemand, done := true }
  broken := { facts := [(saidUsageControl, true)], deed := givesOnDemand, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveOnDemand.watch : Watch mayGiveOnDemand where read := fun es => onlyAbout (mayGiveOnDemandCases.flatMap (·.2.2)) (networkSteps nwOffersOnDemand .whole es)

def expiresInAmfCases : List StepCase :=
  [([supportsUsageControl], [], [dropsSliceLocally]),
   ([], [supportsUsageControl], [commandsAllowedWithout]),
   ([supportsUsageControl, expiredInAlt], [], [deletesAltEntryNw])]

/-- At expiry in the AMF, the S-NSSAI leaves the allowed NSSAI of the access: locally for a UE supporting usage control, by a CONFIGURATION UPDATE COMMAND otherwise; a replaced or alternative S-NSSAI removed locally loses its entry of the alternative NSSAI. -/
abbrev expiresInAmf : Rule (Step nwInactivityExpires) where
  sources := [⟨"24.501", "4.6.2.9"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase expiresInAmfCases
  demands x := x.done = true
  respected := { facts := [(supportsUsageControl, true)], deed := dropsSliceLocally, done := true }
  broken := { facts := [(supportsUsageControl, true)], deed := dropsSliceLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiresInAmf.watch : Watch expiresInAmf where read := fun es => onlyAbout (expiresInAmfCases.flatMap (·.2.2)) (networkSteps nwInactivityExpires .whole es)

def mayTellExpiryCases : List StepCase :=
  [([supportsUsageControl], [], [commandsNewAllowed])]

/-- For a UE supporting usage control, the AMF may send the new allowed NSSAI in a CONFIGURATION UPDATE COMMAND. -/
abbrev mayTellExpiry : Rule (Step nwInactivityExpires) where
  sources := [⟨"24.501", "4.6.2.9"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayTellExpiryCases
  demands x := x.done = true
  respected := { facts := [(supportsUsageControl, true)], deed := commandsNewAllowed, done := true }
  broken := { facts := [(supportsUsageControl, true)], deed := commandsNewAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTellExpiry.watch : Watch mayTellExpiry where read := fun es => onlyAbout (mayTellExpiryCases.flatMap (·.2.2)) (networkSteps nwInactivityExpires .whole es)

def expiresInUeCases : List StepCase :=
  [([], [], [dropsSliceLocally]),
   ([sliceInAlternative], [], [deletesAlternativeEntry])]

/-- At expiry in the UE, the S-NSSAI leaves the allowed NSSAI of the access, and its alternative NSSAI entry goes. -/
abbrev expiresInUe : Rule (Step ueInactivityExpires) where
  sources := [⟨"24.501", "4.6.2.9"⟩, ⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase expiresInUeCases
  demands x := x.done = true
  respected := { facts := [], deed := dropsSliceLocally, done := true }
  broken := { facts := [], deed := dropsSliceLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiresInUe.watch : Watch expiresInUe where read := fun es => onlyAbout (expiresInUeCases.flatMap (·.2.2)) (ueSteps ueInactivityExpires .whole es)

def onDemandFollowsConfiguredCases : List StepCase :=
  [([onDemandToo], [], [deletesOnDemandToo])]

/-- S-NSSAIs deleted from the configured NSSAI also leave the on-demand NSSAI. -/
abbrev onDemandFollowsConfigured : Rule (Step ueDropsConfiguredSlice) where
  sources := [⟨"24.501", "4.6.2.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onDemandFollowsConfiguredCases
  demands x := x.done = true
  respected := { facts := [(onDemandToo, true)], deed := deletesOnDemandToo, done := true }
  broken := { facts := [(onDemandToo, true)], deed := deletesOnDemandToo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onDemandFollowsConfigured.watch : Watch onDemandFollowsConfigured where read := fun es => onlyAbout (onDemandFollowsConfiguredCases.flatMap (·.2.2)) (ueSteps ueDropsConfiguredSlice .whole es)

def locatesInAosCases : List StepCase :=
  [([cellListed], [], [considersInsideAos]),
   ([], [cellListed], [considersOutsideAos])]

/-- The UE is inside the NS-AoS of an S-NSSAI when its serving cell is among the cells of its location validity information, outside otherwise. -/
abbrev locatesInAos : Rule (Step ueLocatesInAos) where
  sources := [⟨"24.501", "4.6.2.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase locatesInAosCases
  demands x := x.done = true
  respected := { facts := [(cellListed, true)], deed := considersInsideAos, done := true }
  broken := { facts := [(cellListed, true)], deed := considersInsideAos, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locatesInAos.watch : Watch locatesInAos where read := fun es => onlyAbout (locatesInAosCases.flatMap (·.2.2)) (ueSteps ueLocatesInAos .whole es)

def mayRequestInsideAosCases : List StepCase :=
  [([insideNsAos, aosSliceRejectedHere], [], [requestsAosSlice])]

/-- Inside the NS-AoS, the UE may request the S-NSSAI even if it is rejected for the current registration area or partially rejected. -/
abbrev mayRequestInsideAos : Rule (Step ueRequestsAosSlice) where
  sources := [⟨"24.501", "4.6.2.10"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRequestInsideAosCases
  demands x := x.done = true
  respected := { facts := [(insideNsAos, true), (aosSliceRejectedHere, true)], deed := requestsAosSlice, done := true }
  broken := { facts := [(insideNsAos, true), (aosSliceRejectedHere, true)], deed := requestsAosSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRequestInsideAos.watch : Watch mayRequestInsideAos where read := fun es => onlyAbout (mayRequestInsideAosCases.flatMap (·.2.2)) (ueSteps ueRequestsAosSlice .whole es)

def mayAdjustByAosCases : List StepCase :=
  [([ueOutsideAos], [], [givesAllowedWithoutAos]),
   ([ueOutsideAos], [], [asksSmfAosRelease]),
   ([insideNsAos], [], [givesAllowedWithAos])]

/-- For a UE in 5GMM-CONNECTED without location validity support, outside the NS-AoS the AMF may give the allowed or partially allowed NSSAI without the S-NSSAI, or ask the SMF to release its PDU sessions; inside, it may give them with it. -/
abbrev mayAdjustByAos : Rule (Step nwMeetsAos) where
  sources := [⟨"24.501", "4.6.2.10"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayAdjustByAosCases
  demands x := x.done = true
  respected := { facts := [(ueOutsideAos, true)], deed := givesAllowedWithoutAos, done := true }
  broken := { facts := [(ueOutsideAos, true)], deed := givesAllowedWithoutAos, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAdjustByAos.watch : Watch mayAdjustByAos where read := fun es => onlyAbout (mayAdjustByAosCases.flatMap (·.2.2)) (networkSteps nwMeetsAos .whole es)

def mayCongestAosCases : List StepCase :=
  [([ueOutsideAos], [], [congestsAosSlice])]

/-- Outside the NS-AoS, the AMF may apply S-NSSAI based congestion control to a PDU session request of such a UE. -/
abbrev mayCongestAos : Rule (Step nwGetsAosSession) where
  sources := [⟨"24.501", "4.6.2.10"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayCongestAosCases
  demands x := x.done = true
  respected := { facts := [(ueOutsideAos, true)], deed := congestsAosSlice, done := true }
  broken := { facts := [(ueOutsideAos, true)], deed := congestsAosSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayCongestAos.watch : Watch mayCongestAos where read := fun es => onlyAbout (mayCongestAosCases.flatMap (·.2.2)) (networkSteps nwGetsAosSession .whole es)

def aosFor3gppOnlyCases : List StepCase :=
  [([], [], [locationValidityFor3gpp])]

/-- Location validity information concerns 3GPP access only. -/
abbrev aosFor3gppOnly : Rule (Step nwGivesLocationValidity) where
  sources := [⟨"24.501", "4.6.2.10"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase aosFor3gppOnlyCases
  demands x := x.done = true
  respected := { facts := [], deed := locationValidityFor3gpp, done := true }
  broken := { facts := [], deed := locationValidityFor3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aosFor3gppOnly.watch : Watch aosFor3gppOnly where read := fun es => onlyAbout (aosFor3gppOnlyCases.flatMap (·.2.2)) (networkSteps nwGivesLocationValidity .whole es)

def placesPartialSliceCases : List StepCase :=
  [([allowedHereNotEverywhere, partialNeedsNssaa, nssaaAhead], [forOnboarding], [putsPartialInPending]),
   ([allowedHereNotEverywhere, partialNeedsNssaa, nssaaPassed], [forOnboarding], [putsInPartAllowed]),
   ([allowedHereNotEverywhere], [partialNeedsNssaa, nsacMaxUes, forOnboarding], [putsInPartAllowed]),
   ([rejectedHereNotEverywhere, partialNeedsNssaa, nssaaSkipped], [forOnboarding], [putsInPartRejected]),
   ([rejectedHereNotEverywhere, partialNeedsNssaa, nssaaAhead], [forOnboarding], [putsPartialInPending]),
   ([rejectedHereNotEverywhere, partialNeedsNssaa, nssaaPassed], [forOnboarding], [putsInEitherPartial]),
   ([rejectedHereNotEverywhere, inactivityOnAmf], [partialNeedsNssaa, nsacMaxUes, forOnboarding], [putsInPartRejected]),
   ([rejectedHereNotEverywhere], [inactivityOnAmf, partialNeedsNssaa, nsacMaxUes, forOnboarding], [putsInEitherPartial])]

/-- For an S-NSSAI allowed here but not in all TAs: with NSSAA, pending NSSAI before it and partially allowed NSSAI after success; otherwise, unless under NSAC for the maximum number of UEs, partially allowed NSSAI. For one rejected here but not in all TAs: with NSSAA, partially rejected if the AMF skips it, pending before it, partially allowed or rejected after success; with an inactivity timer on the AMF side, partially rejected; otherwise, unless under NSAC for the maximum number of UEs, partially allowed or rejected. -/
abbrev placesPartialSlice : Rule (Step nwPlacesPartialSlice) where
  sources := [⟨"24.501", "4.6.2.11"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase placesPartialSliceCases
  demands x := x.done = true
  respected := { facts := [(allowedHereNotEverywhere, true), (partialNeedsNssaa, true), (nssaaAhead, true), (forOnboarding, false)], deed := putsPartialInPending, done := true }
  broken := { facts := [(allowedHereNotEverywhere, true), (partialNeedsNssaa, true), (nssaaAhead, true), (forOnboarding, false)], deed := putsPartialInPending, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def placesPartialSlice.watch : Watch placesPartialSlice where read := fun es => onlyAbout (placesPartialSliceCases.flatMap (·.2.2)) (networkSteps nwPlacesPartialSlice .whole es)

def partialUnderNsacCases : List StepCase :=
  [([allowedHereNotEverywhere, nsacMaxUes], [partialNeedsNssaa, forOnboarding], [allowsAndShrinksArea]),
   ([rejectedHereNotEverywhere, nsacMaxUes], [partialNeedsNssaa, forOnboarding], [putsInPartRejected])]

/-- Under NSAC for the maximum number of UEs, the AMF should put an S-NSSAI allowed here in the allowed NSSAI and shrink the registration area to where it is allowed, and one rejected here in the partially rejected NSSAI. -/
abbrev partialUnderNsac : Rule (Step nwPlacesPartialSlice) where
  sources := [⟨"24.501", "4.6.2.11"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase partialUnderNsacCases
  demands x := x.done = true
  respected := { facts := [(allowedHereNotEverywhere, true), (nsacMaxUes, true), (partialNeedsNssaa, false), (forOnboarding, false)], deed := allowsAndShrinksArea, done := true }
  broken := { facts := [(allowedHereNotEverywhere, true), (nsacMaxUes, true), (partialNeedsNssaa, false), (forOnboarding, false)], deed := allowsAndShrinksArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUnderNsac.watch : Watch partialUnderNsac where read := fun es => onlyAbout (partialUnderNsacCases.flatMap (·.2.2)) (networkSteps nwPlacesPartialSlice .whole es)

def noPartialForOnboardingCases : List StepCase :=
  [([forOnboarding], [], [putsInPartAllowed]),
   ([forOnboarding], [], [putsInPartRejected]),
   ([forOnboarding], [], [putsInEitherPartial])]

/-- No partial network slice handling for a UE registering or registered for onboarding services in SNPN. -/
abbrev noPartialForOnboarding : Rule (Step nwPlacesPartialSlice) where
  sources := [⟨"24.501", "4.6.2.11"⟩, ⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noPartialForOnboardingCases
  demands x := x.done = false
  respected := { facts := [(forOnboarding, true)], deed := putsInPartAllowed, done := false }
  broken := { facts := [(forOnboarding, true)], deed := putsInPartAllowed, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPartialForOnboarding.watch : Watch noPartialForOnboarding where read := fun es => onlyAbout (noPartialForOnboardingCases.flatMap (·.2.2)) (networkSteps nwPlacesPartialSlice .whole es)

def givesChangedPartialCases : List StepCase :=
  [([], [], [givesNewPartial])]

/-- Changed partially allowed or partially rejected NSSAIs go to the UE. -/
abbrev givesChangedPartial : Rule (Step nwPartialChanges) where
  sources := [⟨"24.501", "4.6.2.11"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesChangedPartialCases
  demands x := x.done = true
  respected := { facts := [], deed := givesNewPartial, done := true }
  broken := { facts := [], deed := givesNewPartial, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesChangedPartial.watch : Watch givesChangedPartial where read := fun es => onlyAbout (givesChangedPartialCases.flatMap (·.2.2)) (networkSteps nwPartialChanges .whole es)

def takesPartialListsCases : List StepCase :=
  [([getsPartAllowed], [], [treatsPartAllowedAsAllowed]),
   ([getsPartRejected], [], [storesPartRejected])]

/-- The UE treats the S-NSSAIs of a partially allowed NSSAI as allowed for the registration area and stores both lists. -/
abbrev takesPartialLists : Rule (Step ueGetsPartialLists) where
  sources := [⟨"24.501", "4.6.2.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesPartialListsCases
  demands x := x.done = true
  respected := { facts := [(getsPartAllowed, true)], deed := treatsPartAllowedAsAllowed, done := true }
  broken := { facts := [(getsPartAllowed, true)], deed := treatsPartAllowedAsAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesPartialLists.watch : Watch takesPartialLists where read := fun es => onlyAbout (takesPartialListsCases.flatMap (·.2.2)) (ueSteps ueGetsPartialLists .whole es)

def noRequestWherePartRejectedCases : List StepCase :=
  [([], [], [requestsPartRejectedSlice])]

/-- The UE does not request an S-NSSAI in a TA that rejects it by the partially rejected NSSAI. -/
abbrev noRequestWherePartRejected : Rule (Step ueRequestsPartialRejected) where
  sources := [⟨"24.501", "4.6.2.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRequestWherePartRejectedCases
  demands x := x.done = false
  respected := { facts := [], deed := requestsPartRejectedSlice, done := false }
  broken := { facts := [], deed := requestsPartRejectedSlice, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRequestWherePartRejected.watch : Watch noRequestWherePartRejected where read := fun es => onlyAbout (noRequestWherePartRejectedCases.flatMap (·.2.2)) (ueSteps ueRequestsPartialRejected .whole es)

def keepsOneAllowedCases : List StepCase :=
  [([], [], [allowedNotEmpty])]

/-- The allowed NSSAI keeps at least one S-NSSAI. -/
abbrev keepsOneAllowed : Rule (Step nwAllocatesAllowed) where
  sources := [⟨"24.501", "4.6.2.11"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase keepsOneAllowedCases
  demands x := x.done = true
  respected := { facts := [], deed := allowedNotEmpty, done := true }
  broken := { facts := [], deed := allowedNotEmpty, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsOneAllowed.watch : Watch keepsOneAllowed where read := fun es => onlyAbout (keepsOneAllowedCases.flatMap (·.2.2)) (networkSteps nwAllocatesAllowed .whole es)

end FiveG.Nas
