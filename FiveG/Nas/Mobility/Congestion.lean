import FiveG.Nas.Mobility.Vocabulary

/-! NAS level mobility management congestion control, DNN and S-NSSAI based congestion control (24.501 5.3.9, 5.3.10, 5.3.11). -/
namespace FiveG.Nas

def mayRejectInCongestionCases : List StepCase :=
  [([mmCongested], [congestionExempt], [rejectsRequest])]

/-- Under 5GMM signalling congestion, the AMF may reject 5GMM signalling requests, as 23.501 says. -/
abbrev mayRejectInCongestion : Rule (Step getsMmRequest) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayRejectInCongestionCases
  demands x := x.done = true
  respected := { facts := [(mmCongested, true), (congestionExempt, false)], deed := rejectsRequest, done := true }
  broken := { facts := [(mmCongested, true), (congestionExempt, false)], deed := rejectsRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRejectInCongestion.watch : Watch mayRejectInCongestion where read := fun es => onlyAbout (mayRejectInCongestionCases.flatMap (·.2.2)) (networkSteps getsMmRequest .whole es)

def shouldSpareRequestsCases : List StepCase :=
  [([mmCongested, congestionExempt], [], [rejectsRequest])]

/-- It should not reject requests for emergency services or emergency services fallback, from UEs configured for high priority access, DEREGISTRATION REQUEST, requests for mobile terminated services triggered by paging or a notification, initial or mobility and periodic registrations with emergency indicated by lower layers, or mobility registration updates reporting unavailability due to discontinuous coverage. -/
abbrev shouldSpareRequests : Rule (Step getsMmRequest) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldSpareRequestsCases
  demands x := x.done = false
  respected := { facts := [(mmCongested, true), (congestionExempt, true)], deed := rejectsRequest, done := false }
  broken := { facts := [(mmCongested, true), (congestionExempt, true)], deed := rejectsRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldSpareRequests.watch : Watch shouldSpareRequests where read := fun es => onlyAbout (shouldSpareRequestsCases.flatMap (·.2.2)) (networkSteps getsMmRequest .whole es)

def shouldDesynchroniseT3346Cases : List StepCase :=
  [([], [], [desynchronisesT3346])]

/-- The AMF should choose T3346 values for the rejected UEs whose timeouts are not synchronised. -/
abbrev shouldDesynchroniseT3346 : Rule (Step rejectsForCongestion) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldDesynchroniseT3346Cases
  demands x := x.done = true
  respected := { facts := [], deed := desynchronisesT3346, done := true }
  broken := { facts := [], deed := desynchronisesT3346, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "synchrony shows only across many UEs"
def shouldDesynchroniseT3346.watch : Watch shouldDesynchroniseT3346 where read := fun es => onlyAbout (shouldDesynchroniseT3346Cases.flatMap (·.2.2)) (networkSteps rejectsForCongestion .whole es)

def mayGiveOtherCauseInLocalizedSnpnCases : List StepCase :=
  [([localizedSnpnAccess], [], [putsOtherCause])]

/-- For an SNPN providing access for localized services, the AMF may include a cause value other than #22 without T3346, so that the UE selects another SNPN. -/
abbrev mayGiveOtherCauseInLocalizedSnpn : Rule (Step rejectsForCongestion) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveOtherCauseInLocalizedSnpnCases
  demands x := x.done = true
  respected := { facts := [(localizedSnpnAccess, true)], deed := putsOtherCause, done := true }
  broken := { facts := [(localizedSnpnAccess, true)], deed := putsOtherCause, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveOtherCauseInLocalizedSnpn.watch : Watch mayGiveOtherCauseInLocalizedSnpn where read := fun es => onlyAbout (mayGiveOtherCauseInLocalizedSnpnCases.flatMap (·.2.2)) (networkSteps rejectsForCongestion .whole es)

def startsT3346FromRejectCases : List StepCase :=
  [([], [], [startsT3346Given]),
   ([samePlmnOnBoth], [], [startsT3346Given, t3346OnBoth])]

/-- The UE starts T3346 with the value received in the 5GMM reject; registered in the same PLMN over both accesses, it applies it to both. -/
abbrev startsT3346FromReject : Rule (Step getsT3346) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsT3346FromRejectCases
  demands x := x.done = true
  respected := { facts := [], deed := startsT3346Given, done := true }
  broken := { facts := [], deed := startsT3346Given, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3346FromReject.watch : Watch startsT3346FromReject where read := fun es => onlyAbout (startsT3346FromRejectCases.flatMap (·.2.2)) (ueSteps getsT3346 .whole es)

def pagingStopsT3346Cases : List StepCase :=
  [([runs t3346, samePlmnOnBoth], [musimDeclines], [stopsT3346Both, answersPagingOrNotification])]

/-- Paged or notified while T3346 runs, a UE registered to the same PLMN over both accesses stops T3346 for both accesses and responds as 5.6.2 and 5.6.3 say. -/
abbrev pagingStopsT3346 : Rule (Step pagedOrNotified) where
  sources := [⟨"24.501", "5.3.9"⟩, ⟨"24.501", "5.6.2"⟩, ⟨"24.501", "5.6.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pagingStopsT3346Cases
  demands x := x.done = true
  respected := { facts := [((runs t3346), true), (samePlmnOnBoth, true), (musimDeclines, false)], deed := stopsT3346Both, done := true }
  broken := { facts := [((runs t3346), true), (samePlmnOnBoth, true), (musimDeclines, false)], deed := stopsT3346Both, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingStopsT3346.watch : Watch pagingStopsT3346 where read := fun es => onlyAbout (pagingStopsT3346Cases.flatMap (·.2.2)) (ueSteps pagedOrNotified .whole es)

def t3346KeptWhenDeregisteredCases : List StepCase :=
  [([runs t3346, staysOnSameUsim], [], [stops t3346])]

/-- T3346 running when the UE enters 5GMM-DEREGISTERED keeps running while the UE stays switched on with the same USIM. -/
abbrev t3346KeptWhenDeregistered : Rule (Step entersDeregisteredState) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3346KeptWhenDeregisteredCases
  demands x := x.done = false
  respected := { facts := [((runs t3346), true), (staysOnSameUsim, true)], deed := stops t3346, done := false }
  broken := { facts := [((runs t3346), true), (staysOnSameUsim, true)], deed := stops t3346, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3346KeptWhenDeregistered.watch : Watch t3346KeptWhenDeregistered where read := fun es => onlyAbout (t3346KeptWhenDeregisteredCases.flatMap (·.2.2)) (ueSteps entersDeregisteredState .whole es)

def t3346AfterSwitchOnCases : List StepCase :=
  [([remainingLonger, elapsedKnown], [], [restartsT3346Rest]),
   ([], [elapsedKnown], [restartsT3346Left])]

/-- Switched on again with the same USIM, the UE restarts T3346 with the time left minus the time elapsed when the former is greater, and with the time left when it cannot tell the time elapsed. -/
abbrev t3346AfterSwitchOn : Rule (Step switchedOnAgain) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3346AfterSwitchOnCases
  demands x := x.done = true
  respected := { facts := [(remainingLonger, true), (elapsedKnown, true)], deed := restartsT3346Rest, done := true }
  broken := { facts := [(remainingLonger, true), (elapsedKnown, true)], deed := restartsT3346Rest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3346AfterSwitchOn.watch : Watch t3346AfterSwitchOn where read := fun es => onlyAbout (t3346AfterSwitchOnCases.flatMap (·.2.2)) (ueSteps switchedOnAgain .whole es)

def t3346StopsInNewNetworkCases : List StepCase :=
  [([runs t3346], [], [stops t3346])]

/-- In a new PLMN or SNPN, not equivalent to the one where T3346 was started, the UE stops T3346 when it initiates 5GMM procedures there. -/
abbrev t3346StopsInNewNetwork : Rule (Step startsProcedureInNewNetwork) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3346StopsInNewNetworkCases
  demands x := x.done = true
  respected := { facts := [((runs t3346), true)], deed := stops t3346, done := true }
  broken := { facts := [((runs t3346), true)], deed := stops t3346, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3346StopsInNewNetwork.watch : Watch t3346StopsInNewNetwork where read := fun es => onlyAbout (t3346StopsInNewNetworkCases.flatMap (·.2.2)) (ueSteps startsProcedureInNewNetwork .whole es)

def t3346AreaChangeCases : List StepCase :=
  [([runs t3346, updated5u1], [], [setsNotUpdated, enters attemptingUpdate])]

/-- After a change of registration area with T3346 running and 5U1 UPDATED, the UE sets 5U2 NOT UPDATED and enters 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE. -/
abbrev t3346AreaChange : Rule (Step registrationAreaChanged) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3346AreaChangeCases
  demands x := x.done = true
  respected := { facts := [((runs t3346), true), (updated5u1, true)], deed := setsNotUpdated, done := true }
  broken := { facts := [((runs t3346), true), (updated5u1, true)], deed := setsNotUpdated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3346AreaChange.watch : Watch t3346AreaChange where read := fun es => onlyAbout (t3346AreaChangeCases.flatMap (·.2.2)) (ueSteps registrationAreaChanged .whole es)

def mayStartDespiteT3346Cases : List StepCase :=
  [([t3346RunningOrOff, highPriority], [], [mayStartMmProcedure]),
   ([t3346RunningOrOff, forEmergencyOrFallback], [], [mayStartMmProcedure]),
   ([t3346RunningOrOff, reportsUnavailabilityDc], [], [mayStartMmProcedure])]

/-- With T3346 running or deactivated, a UE configured for high priority access, one that needs signalling for emergency services or emergency services fallback, or one reporting unavailability due to discontinuous coverage may initiate 5GMM procedures. -/
abbrev mayStartDespiteT3346 : Rule (Step needsMmProcedure) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayStartDespiteT3346Cases
  demands x := x.done = true
  respected := { facts := [(t3346RunningOrOff, true), (highPriority, true)], deed := mayStartMmProcedure, done := true }
  broken := { facts := [(t3346RunningOrOff, true), (highPriority, true)], deed := mayStartMmProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStartDespiteT3346.watch : Watch mayStartDespiteT3346 where read := fun es => onlyAbout (mayStartDespiteT3346Cases.flatMap (·.2.2)) (ueSteps needsMmProcedure .whole es)

/-- The cases of `amfMayStartDnnCongestion`.
Differs: FiveG.Nas.mayStartDnnCongestionCases, the same cases for another rule -/
def amfMayStartDnnCongestionCases : List StepCase :=
  [([dnnCriteria], [], [startsDnnCongestion])]

/-- The AMF may start DNN based congestion control when DNN congestion criteria of 23.501 are met. -/
abbrev amfMayStartDnnCongestion : Rule (Step meetsCongestion) where
  sources := [⟨"24.501", "5.3.10"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayStartDnnCongestionCases
  demands x := x.done = true
  respected := { facts := [(dnnCriteria, true)], deed := startsDnnCongestion, done := true }
  broken := { facts := [(dnnCriteria, true)], deed := startsDnnCongestion, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayStartDnnCongestion.watch : Watch amfMayStartDnnCongestion where read := fun es => onlyAbout (amfMayStartDnnCongestionCases.flatMap (·.2.2)) (networkSteps meetsCongestion .whole es)

def amfMayStartSliceCongestionCases : List StepCase :=
  [([sliceCriteria], [], [startsSliceCongestion]),
   ([outsideNsAosRequest], [], [startsSliceCongestion])]

/-- The AMF may start S-NSSAI based congestion control when S-NSSAI congestion criteria are met, or when a UE without support of location validity asks for a PDU session of an S-NSSAI limited by NS-AoS from outside the NS-AoS. -/
abbrev amfMayStartSliceCongestion : Rule (Step meetsCongestion) where
  sources := [⟨"24.501", "5.3.11"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayStartSliceCongestionCases
  demands x := x.done = true
  respected := { facts := [(sliceCriteria, true)], deed := startsSliceCongestion, done := true }
  broken := { facts := [(sliceCriteria, true)], deed := startsSliceCongestion, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayStartSliceCongestion.watch : Watch amfMayStartSliceCongestion where read := fun es => onlyAbout (amfMayStartSliceCongestionCases.flatMap (·.2.2)) (networkSteps meetsCongestion .whole es)

/-- The cases of `amfUsesSelectedDnn`.
Differs: FiveG.Nas.usesSelectedDnnAndSliceCases, the same cases for another rule -/
def amfUsesSelectedDnnCases : List StepCase :=
  [([noDnnGiven], [emergencyRequest], [usesSelectedDnn]),
   ([noSliceGiven], [emergencyRequest], [usesSelectedSlice])]

/-- When the UE gives no DNN for a non-emergency PDU session, the AMF uses the selected DNN or that of the PDU session of the 5GSM procedure; when it gives no S-NSSAI, the selected S-NSSAI or that of the session. -/
abbrev amfUsesSelectedDnn : Rule (Step checksCongestion) where
  sources := [⟨"24.501", "5.3.10"⟩, ⟨"24.501", "5.3.11"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfUsesSelectedDnnCases
  demands x := x.done = true
  respected := { facts := [(noDnnGiven, true), (emergencyRequest, false)], deed := usesSelectedDnn, done := true }
  broken := { facts := [(noDnnGiven, true), (emergencyRequest, false)], deed := usesSelectedDnn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfUsesSelectedDnn.watch : Watch amfUsesSelectedDnn where read := fun es => onlyAbout (amfUsesSelectedDnnCases.flatMap (·.2.2)) (networkSteps checksCongestion .whole es)

def amfDnnCongestionAs545Cases : List StepCase :=
  [([], [], [dnnControlAs545])]

/-- With DNN based congestion control activated, the AMF performs the congestion control of 5.4.5. -/
abbrev amfDnnCongestionAs545 : Rule (Step dnnCongestionActive) where
  sources := [⟨"24.501", "5.3.10"⟩, ⟨"24.501", "5.4.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfDnnCongestionAs545Cases
  demands x := x.done = true
  respected := { facts := [], deed := dnnControlAs545, done := true }
  broken := { facts := [], deed := dnnControlAs545, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDnnCongestionAs545.watch : Watch amfDnnCongestionAs545 where read := fun es => onlyAbout (amfDnnCongestionAs545Cases.flatMap (·.2.2)) (networkSteps dnnCongestionActive .whole es)

def ueDnnCongestionAs627Cases : List StepCase :=
  [([], [], [controlAs627])]

/-- The UE then performs the congestion control of 5.4.5 and 6.2.7. -/
abbrev ueDnnCongestionAs627 : Rule (Step dnnCongestionActive) where
  sources := [⟨"24.501", "5.3.10"⟩, ⟨"24.501", "5.4.5"⟩, ⟨"24.501", "6.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueDnnCongestionAs627Cases
  demands x := x.done = true
  respected := { facts := [], deed := controlAs627, done := true }
  broken := { facts := [], deed := controlAs627, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDnnCongestionAs627.watch : Watch ueDnnCongestionAs627 where read := fun es => onlyAbout (ueDnnCongestionAs627Cases.flatMap (·.2.2)) (ueSteps dnnCongestionActive .whole es)

def amfSliceCongestionAs545Cases : List StepCase :=
  [([], [], [sliceControlAs545])]

/-- With S-NSSAI based congestion control activated, the AMF performs the congestion control of 5.4.5. -/
abbrev amfSliceCongestionAs545 : Rule (Step sliceCongestionActive) where
  sources := [⟨"24.501", "5.3.11"⟩, ⟨"24.501", "5.4.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfSliceCongestionAs545Cases
  demands x := x.done = true
  respected := { facts := [], deed := sliceControlAs545, done := true }
  broken := { facts := [], deed := sliceControlAs545, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfSliceCongestionAs545.watch : Watch amfSliceCongestionAs545 where read := fun es => onlyAbout (amfSliceCongestionAs545Cases.flatMap (·.2.2)) (networkSteps sliceCongestionActive .whole es)

def ueSliceCongestionAs628Cases : List StepCase :=
  [([], [], [controlAs628])]

/-- The UE then performs the congestion control of 5.4.5 and 6.2.8. -/
abbrev ueSliceCongestionAs628 : Rule (Step sliceCongestionActive) where
  sources := [⟨"24.501", "5.3.11"⟩, ⟨"24.501", "5.4.5"⟩, ⟨"24.501", "6.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSliceCongestionAs628Cases
  demands x := x.done = true
  respected := { facts := [], deed := controlAs628, done := true }
  broken := { facts := [], deed := controlAs628, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSliceCongestionAs628.watch : Watch ueSliceCongestionAs628 where read := fun es => onlyAbout (ueSliceCongestionAs628Cases.flatMap (·.2.2)) (ueSteps sliceCongestionActive .whole es)

end FiveG.Nas
