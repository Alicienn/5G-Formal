import FiveG.Nas.Registration.Vocabulary

/-! What the UE does after the REGISTRATION REJECT of an initial registration, where no other message with the same cause asks for the same (24.501 5.5.1.2.5, 5.5.1.2.6, 5.5.1.2.6A) -/
namespace FiveG.Nas

def discardsUnprotectedRejectCases : List StepCase :=
  [([causeIs 76], [withIntegrity], [discardsRegistrationReject]),
   ([causeIs 78], [withIntegrity], [discardsRegistrationReject]),
   ([causeIs 81], [withIntegrity], [discardsRegistrationReject]),
   ([causeIs 82], [withIntegrity], [discardsRegistrationReject]),
   ([causeIs 62], [withIntegrity], [treatsAsUnprotected62])]

/-- Without integrity protection, the UE discards a REGISTRATION REJECT with #76, #78, #81 or #82, and behaves as 5.3.20.2 says for one with #62. -/
abbrev discardsUnprotectedReject : Rule (Step getsInitialReject) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase discardsUnprotectedRejectCases
  demands x := x.done = true
  respected := { facts := [(causeIs 76, true), (withIntegrity, false)], deed := discardsRegistrationReject, done := true }
  broken := { facts := [(causeIs 76, true), (withIntegrity, false)], deed := discardsRegistrationReject, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsUnprotectedReject.watch : Watch discardsUnprotectedReject where read := fun es => onlyAbout (discardsUnprotectedRejectCases.flatMap (·.2.2)) (ueSteps getsInitialReject .whole es)

def treatsRejectAsAbnormalCases : List StepCase :=
  [([causeIs 11, snpnCell, snpnMode], [], [takesRejectAsAbnormalCase]),
   ([causeIs 31, snpnCell, snpnMode], [], [takesRejectAsAbnormalCase]),
   ([causeIs 73, snpnCell, snpnMode], [], [takesRejectAsAbnormalCase]),
   ([causeIs 80, snpnCell, snpnMode], [], [takesRejectAsAbnormalCase]),
   ([causeIs 76, snpnCell, snpnMode, withIntegrity], [], [takesRejectAsAbnormalCase]),
   ([causeIs 15, over .non], [], [takesRejectAsAbnormalCase]),
   ([causeIs 31, over .non], [], [takesRejectAsAbnormalCase]),
   ([causeIs 36, over .non], [], [takesRejectAsAbnormalCase]),
   ([causeIs 80, over .non], [], [takesRejectAsAbnormalCase]),
   ([causeIs 76, over .non, withIntegrity], [], [takesRejectAsAbnormalCase]),
   ([causeIs 72, over .gpp], [], [takesRejectAsAbnormalCase]),
   ([causeIs 74], [snpnCell], [takesRejectAsAbnormalCase]),
   ([causeIs 75], [snpnCell], [takesRejectAsAbnormalCase]),
   ([causeIs 75], [uniqueSnpnIdentity], [takesRejectAsAbnormalCase]),
   ([causeIs 31], [askedCiotAndS1], [takesRejectAsAbnormalCase]),
   ([causeIs 36], [iabNode], [takesRejectAsAbnormalCase]),
   ([causeIs 10], [actsForAun3, forUpdate], [takesRejectAsAbnormalCase]),
   ([causeIs 10], [registersOverWireline, forUpdate], [takesRejectAsAbnormalCase]),
   ([causeIs 77], [registersOverWireline], [takesRejectAsAbnormalCase]),
   ([causeIs 77, actsForFnBrg], [], [takesRejectAsAbnormalCase]),
   ([causeIs 78, withIntegrity], [satelliteCombination], [takesRejectAsAbnormalCase]),
   ([causeIs 79], [registrationRequestHad "the CAA-level UAV ID"], [takesRejectAsAbnormalCase]),
   ([causeIs 80], [registeredForDisasterNow, forUpdate], [takesRejectAsAbnormalCase]),
   ([causeIs 80, forUpdate], [disasterUpdate], [takesRejectAsAbnormalCase]),
   ([causeIs 81, withIntegrity], [usesN3iwf], [takesRejectAsAbnormalCase]),
   ([causeIs 81, withIntegrity], [registrationRequestHad "support of slice-based N3IWF selection"], [takesRejectAsAbnormalCase]),
   ([causeIs 82, withIntegrity], [usesTngf], [takesRejectAsAbnormalCase]),
   ([causeIs 82, withIntegrity], [registrationRequestHad "support of slice-based TNGF selection"], [takesRejectAsAbnormalCase])]

/-- The UE treats as an abnormal case a cause received where it does not apply: from an SNPN cell in SNPN access operation mode for #11, #31, #73, #76, #80, elsewhere for #74 and #75; over the wrong access; without what the cause is about in the request or in the UE. #10 has such cases only at an initial registration; for #80 what the request must have said depends on the registration. -/
abbrev treatsRejectAsAbnormal : Rule (Step getsInitialReject) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase treatsRejectAsAbnormalCases
  demands x := x.done = true
  respected := { facts := [(causeIs 11, true), (snpnCell, true), (snpnMode, true)], deed := takesRejectAsAbnormalCase, done := true }
  broken := { facts := [(causeIs 11, true), (snpnCell, true), (snpnMode, true)], deed := takesRejectAsAbnormalCase, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def treatsRejectAsAbnormal.watch : Watch treatsRejectAsAbnormal where read := fun es => onlyAbout (treatsRejectAsAbnormalCases.flatMap (·.2.2)) (ueSteps getsInitialReject .whole es)

def treatsCongestionAsAbnormalCases : List StepCase :=
  [([], [t3346InReject], [takesRejectAsAbnormalCase])]

/-- The UE treats #22 as an abnormal case without a T3346 value, or with one that is zero or deactivated. -/
abbrev treatsCongestionAsAbnormal : Rule (Step getsCongestionReject) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase treatsCongestionAsAbnormalCases
  demands x := x.done = true
  respected := { facts := [(t3346InReject, false)], deed := takesRejectAsAbnormalCase, done := true }
  broken := { facts := [(t3346InReject, false)], deed := takesRejectAsAbnormalCase, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def treatsCongestionAsAbnormal.watch : Watch treatsCongestionAsAbnormal where read := fun es => onlyAbout (treatsCongestionAsAbnormalCases.flatMap (·.2.2)) (ueSteps getsCongestionReject .whole es)

def takesT3346FromRejectCases : List StepCase :=
  [([t3346InReject], [], [takesRejectAsAbnormalCase])]

/-- With a T3346 value that is neither zero nor deactivated, the UE does not treat #22 as an abnormal case. -/
abbrev takesT3346FromReject : Rule (Step getsCongestionReject) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesT3346FromRejectCases
  demands x := x.done = false
  respected := { facts := [(t3346InReject, true)], deed := takesRejectAsAbnormalCase, done := false }
  broken := { facts := [(t3346InReject, true)], deed := takesRejectAsAbnormalCase, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesT3346FromReject.watch : Watch takesT3346FromReject where read := fun es => onlyAbout (takesT3346FromRejectCases.flatMap (·.2.2)) (ueSteps getsCongestionReject .whole es)

def handlesEmmAsAttachRejectCases : List StepCase :=
  [([causeIs 3, over .gpp, singleRegistration], [forUpdate], [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi]),
   ([causeIs 6, over .gpp, singleRegistration], [forUpdate], [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi]),
   ([causeIs 7, over .gpp, singleRegistration], [forUpdate], [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi]),
   ([causeIs 11, over .gpp, singleRegistration], [forUpdate], [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi]),
   ([causeIs 12, over .gpp, singleRegistration], [forUpdate], [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi]),
   ([causeIs 13, over .gpp, singleRegistration], [forUpdate], [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi]),
   ([causeIs 15, over .gpp, singleRegistration], [forUpdate], [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi]),
   ([causeIs 31, over .gpp, singleRegistration], [forUpdate], [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi]),
   ([causeIs 78, over .gpp, singleRegistration], [forUpdate], [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi]),
   ([causeIs 3, over .gpp, singleRegistration], [forUpdate], [asAttachReject epsLastTai]),
   ([causeIs 6, over .gpp, singleRegistration], [forUpdate], [asAttachReject epsLastTai]),
   ([causeIs 7, over .gpp, singleRegistration], [forUpdate], [asAttachReject epsLastTai]),
   ([causeIs 11, over .gpp, singleRegistration], [forUpdate], [asAttachReject epsLastTai]),
   ([causeIs 12, over .gpp, singleRegistration], [forUpdate], [asAttachReject epsLastTai]),
   ([causeIs 13, over .gpp, singleRegistration], [forUpdate], [asAttachReject epsLastTai]),
   ([causeIs 15, over .gpp, singleRegistration], [forUpdate], [asAttachReject epsLastTai]),
   ([causeIs 11, over .gpp, singleRegistration], [forUpdate], [asAttachReject attachCounter]),
   ([causeIs 12, over .gpp, singleRegistration], [forUpdate], [asAttachReject attachCounter]),
   ([causeIs 13, over .gpp, singleRegistration], [forUpdate], [asAttachReject attachCounter]),
   ([causeIs 15, over .gpp, singleRegistration], [forUpdate], [asAttachReject attachCounter]),
   ([causeIs 31, over .gpp, singleRegistration], [forUpdate], [asAttachReject attachCounter]),
   ([causeIs 78, over .gpp, singleRegistration], [forUpdate], [asAttachReject attachCounter]),
   ([causeIs 36, singleRegistration], [snpnMode, forUpdate], [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsLastTai, asAttachReject epsTaiList, asAttachReject eKsi, asAttachReject attachCounter])]

/-- In single-registration mode and for a message over 3GPP access, the UE handles its EMM state, EPS update status, 4G-GUTI, TAI list and eKSI as 24.301 says for an attach request rejected with the same cause; also the last visited registered TAI, but for #31 and #78, and the attach attempt counter, but for #3, #6 and #7; for #36, outside SNPN access operation mode. -/
abbrev handlesEmmAsAttachReject : Rule (Step (registrationRejected [3, 6, 7, 11, 12, 13, 15, 31, 36, 78])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase handlesEmmAsAttachRejectCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (causeIs 3, true), (over .gpp, true), (singleRegistration, true)], deed := asAttachReject emmState, done := true }
  broken := { facts := [(forUpdate, false), (causeIs 3, true), (over .gpp, true), (singleRegistration, true)], deed := asAttachReject emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesEmmAsAttachReject.watch : Watch handlesEmmAsAttachReject where read := fun es => onlyAbout (handlesEmmAsAttachRejectCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [3, 6, 7, 11, 12, 13, 15, 31, 36, 78]) [3, 6, 7, 11, 12, 13, 15, 31, 36, 78] es)

def noAreaLimitsCases : List StepCase :=
  [([], [snpnMode, carries 0x1e], [enters limitedService]),
   ([snpnMode], [], [enters limitedService])]

/-- #12: outside SNPN access operation mode when no forbidden TAIs for regional provision of service came, and always in this mode, the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE. -/
abbrev noAreaLimits : Rule (Step (registrationRejected [12])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noAreaLimitsCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, false), (carries 0x1e, false)], deed := enters limitedService, done := true }
  broken := { facts := [(snpnMode, false), (carries 0x1e, false)], deed := enters limitedService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaLimits.watch : Watch noAreaLimits where read := fun es => onlyAbout (noAreaLimitsCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [12]) [12] es)

def noRoamingLimitsCases : List StepCase :=
  [([], [snpnMode, carries 0x1d, forUpdate], [entersLimitedOrSearch]),
   ([snpnMode], [forUpdate], [entersLimitedOrSearch]),
   ([over .gpp, registeredInS1Mode], [singleRegistration], [choosesNetworkAs483]),
   ([over .gpp], [registeredInS1Mode], [performs plmnOrSnpnSelection]),
   ([forUpdate, over .gpp], [], [performs plmnOrSnpnSelection]),
   ([over .gpp, singleRegistration], [], [performs plmnOrSnpnSelection]),
   ([over .non], [], [performs networkSelection])]

/-- #13: with the same conditions, about forbidden TAIs for roaming, the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE or, at its option, PLMN-SEARCH. It performs network selection for non-3GPP access; for 3GPP access, a PLMN or SNPN selection, or the choice of 4.8.3 if it is registered in S1 mode and in dual-registration mode; at an update, it makes this selection over 3GPP access in all cases. -/
abbrev noRoamingLimits : Rule (Step (registrationRejected [13])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noRoamingLimitsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (snpnMode, false), (carries 0x1d, false)], deed := entersLimitedOrSearch, done := true }
  broken := { facts := [(forUpdate, false), (snpnMode, false), (carries 0x1d, false)], deed := entersLimitedOrSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingLimits.watch : Watch noRoamingLimits where read := fun es => onlyAbout (noRoamingLimitsCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [13]) [13] es)

def noCellLimitsCases : List StepCase :=
  [([], [snpnMode, carries 0x1d, integrityProtected, forUpdate], [stores currentTaiRoaming, enters limitedService]),
   ([], [snpnMode, carries 0x1d, satelliteBarredCause, carries 0x63, forUpdate], [stores currentTaiRoaming, enters limitedService]),
   ([snpnMode], [forUpdate], [enters limitedService])]

/-- #15: the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE in SNPN access operation mode, and outside it when no forbidden TAIs for roaming came and the message has neither the extended cause about satellite NG-RAN nor the Access technology utilization control IE, or is not integrity protected; outside this mode, it then stores the current TAI as forbidden for roaming. -/
abbrev noCellLimits : Rule (Step (registrationRejected [15])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noCellLimitsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (snpnMode, false), (carries 0x1d, false), (integrityProtected, false)], deed := stores currentTaiRoaming, done := true }
  broken := { facts := [(forUpdate, false), (snpnMode, false), (carries 0x1d, false), (integrityProtected, false)], deed := stores currentTaiRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellLimits.watch : Watch noCellLimits where read := fun es => onlyAbout (noCellLimitsCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [15]) [15] es)

def refusedLeavesTaiCases : List StepCase :=
  [([carries 0x1d], [snpnMode], [stores currentTaiRoaming]),
   ([integrityProtected, satelliteBarredCause], [snpnMode], [stores currentTaiRoaming]),
   ([integrityProtected, carries 0x63], [snpnMode], [stores currentTaiRoaming])]

/-- #15: outside SNPN access operation mode, the UE does not store the current TAI as forbidden for roaming if forbidden TAIs for roaming came or if the message, integrity protected, has the extended cause about satellite NG-RAN or the Access technology utilization control IE. -/
abbrev refusedLeavesTai : Rule (Step (registrationRejected [15])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase refusedLeavesTaiCases
  demands x := x.done = false
  respected := { facts := [(carries 0x1d, true), (snpnMode, false)], deed := stores currentTaiRoaming, done := false }
  broken := { facts := [(carries 0x1d, true), (snpnMode, false)], deed := stores currentTaiRoaming, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedLeavesTai.watch : Watch refusedLeavesTai where read := fun es => onlyAbout (refusedLeavesTaiCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [15]) [15] es)

def noCellSearchesCases : List StepCase :=
  [([], [forUpdate], [performs cellSearch]),
   ([satelliteBarredCause, integrityProtected, satelliteDisablingAllowed], [], [disablesSatellite]),
   ([satelliteBarredCause], [integrityProtected], [ignoresExtendedCause]),
   ([satelliteBarredCause], [satelliteDisablingAllowed], [ignoresExtendedCause])]

/-- #15: the UE searches for a suitable cell in another tracking area. For the extended cause that satellite NG-RAN is not allowed in the PLMN, it disables its satellite NG-RAN capability if the message was successfully integrity checked and the UE is configured for it, and otherwise ignores this IE. -/
abbrev noCellSearches : Rule (Step (registrationRejected [15])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noCellSearchesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false)], deed := performs cellSearch, done := true }
  broken := { facts := [(forUpdate, false)], deed := performs cellSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellSearches.watch : Watch noCellSearches where read := fun es => onlyAbout (noCellSearchesCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [15]) [15] es)

def noCellKeepsSatelliteCases : List StepCase :=
  [([satelliteBarredCause], [integrityProtected], [disablesSatellite]),
   ([satelliteBarredCause], [satelliteDisablingAllowed], [disablesSatellite])]

/-- #15: with the extended cause that satellite NG-RAN is not allowed in the PLMN, the UE does not disable its satellite NG-RAN capability if the message is not integrity protected or if it is not configured for it. -/
abbrev noCellKeepsSatellite : Rule (Step (registrationRejected [15])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noCellKeepsSatelliteCases
  demands x := x.done = false
  respected := { facts := [(satelliteBarredCause, true), (integrityProtected, false)], deed := disablesSatellite, done := false }
  broken := { facts := [(satelliteBarredCause, true), (integrityProtected, false)], deed := disablesSatellite, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellKeepsSatellite.watch : Watch noCellKeepsSatellite where read := fun es => onlyAbout (noCellKeepsSatelliteCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [15]) [15] es)

def refusedByCongestionCases : List StepCase :=
  [([], [forUpdate], [aborts registrationProcedure, setsUpdateStatus notUpdated, resets registrationCounter, performs staysInCell, performs cellReselection]),
   ([], [registeringForOnboarding, forUpdate], [enters attemptingRegistration]),
   ([registeringForOnboarding], [forUpdate], [entersAttemptingOrSearch]),
   ([over .gpp, singleRegistration], [forUpdate], [asAttachReject emmState, asAttachReject epsStatus, asAttachReject attachCounter])]

/-- #22: the UE aborts the procedure, sets 5U2 NOT UPDATED, resets the registration attempt counter, stays in its cell, reselects cells as usual and enters 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION; registering for onboarding services in SNPN, this state or PLMN-SEARCH. In single-registration mode over 3GPP access, it handles its EMM state, EPS update status and attach attempt counter as 24.301 says for a rejected attach request. -/
abbrev refusedByCongestion : Rule (Step (registrationRejected [22])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase refusedByCongestionCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false)], deed := aborts registrationProcedure, done := true }
  broken := { facts := [(forUpdate, false)], deed := aborts registrationProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedByCongestion.watch : Watch refusedByCongestion where read := fun es => onlyAbout (refusedByCongestionCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [22]) [22] es)

def congestionMaySearchCases : List StepCase :=
  [([registeredForOnboarding], [], [enters plmnSearch, performs snpnSelectionAny])]

/-- #22: registering or registered for onboarding services in SNPN, the UE may enter 5GMM-DEREGISTERED.PLMN-SEARCH and select an SNPN, for onboarding services or not. -/
abbrev congestionMaySearch : Rule (Step (registrationRejected [22])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase congestionMaySearchCases
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, true)], deed := enters plmnSearch, done := true }
  broken := { facts := [(registeredForOnboarding, true)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionMaySearch.watch : Watch congestionMaySearch where read := fun es => onlyAbout (congestionMaySearchCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [22]) [22] es)

def registersAfterCongestionCases : List StepCase :=
  [([initialStillNeeded], [forUpdate], [startsInitialAgain])]

/-- When T3346, started by a REGISTRATION REJECT with #22, expires or is stopped, the UE starts the initial registration if it still needs it. -/
abbrev registersAfterCongestion : Rule (Step rejectBackOffOver) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registersAfterCongestionCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (initialStillNeeded, true)], deed := startsInitialAgain, done := true }
  broken := { facts := [(forUpdate, false), (initialStillNeeded, true)], deed := startsInitialAgain, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersAfterCongestion.watch : Watch registersAfterCongestion where read := fun es => onlyAbout (registersAfterCongestionCases.flatMap (·.2.2)) (ueSteps rejectBackOffOver .whole es)

def redirectsToEpcCases : List StepCase :=
  [([], [forUpdate], [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, disablesN1 .gpp, entersNoCellDeregistered]),
   ([eutraWasDisabled], [forUpdate], [enablesEutra])]

/-- #31: the UE sets 5U3 ROAMING NOT ALLOWED, stores it, deletes 5G-GUTI, last visited registered TAI, TAI list and ngKSI and resets the registration attempt counter. It enables the E-UTRA capability if it was disabled, disables the N1 mode capability for 3GPP access and enters 5GMM-DEREGISTERED.NO-CELL-AVAILABLE. -/
abbrev redirectsToEpc : Rule (Step (registrationRejected [31])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase redirectsToEpcCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(forUpdate, false)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectsToEpc.watch : Watch redirectsToEpc where read := fun es => onlyAbout (redirectsToEpcCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [31]) [31] es)

def noAun3BehindCases : List StepCase :=
  [([actsForAun3], [forUpdate], [aborts registrationProcedure, setsUpdateStatus notUpdated, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, enters deregistered])]

/-- #10, at an initial registration: the 5G-RG that acts for an AUN3 device over wireline access aborts the procedure, sets 5U2 NOT UPDATED, stores it, deletes 5G-GUTI, last visited registered TAI, TAI list and ngKSI, resets the registration attempt counter and enters 5GMM-DEREGISTERED. -/
abbrev noAun3Behind : Rule (Step (registrationRejected [10])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.treatedAsCause ∧ x.inCase noAun3BehindCases
  demands x := x.done = true
  respected := { facts := [(actsForAun3, true), (forUpdate, false)], deed := aborts registrationProcedure, done := true }
  broken := { facts := [(actsForAun3, true), (forUpdate, false)], deed := aborts registrationProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAun3Behind.watch : Watch noAun3Behind where read := fun es => onlyAbout (noAun3BehindCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [10]) [10] es)

def iabForgetsSnpnsCases : List StepCase :=
  [([snpnMode], [], [deletes equivalentSnpns])]

/-- #36: in SNPN access operation mode, the UE deletes the list of equivalent SNPNs, if available. -/
abbrev iabForgetsSnpns : Rule (Step (registrationRejected [36])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase iabForgetsSnpnsCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, true)], deed := deletes equivalentSnpns, done := true }
  broken := { facts := [(snpnMode, true)], deed := deletes equivalentSnpns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabForgetsSnpns.watch : Watch iabForgetsSnpns where read := fun es => onlyAbout (iabForgetsSnpnsCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [36]) [36] es)

def noSlicesAbortsCases : List StepCase :=
  [([], [forUpdate], [aborts registrationProcedure, entersAttemptingOrSearch])]

/-- #62: the UE aborts the procedure and enters 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION or PLMN-SEARCH. -/
abbrev noSlicesAborts : Rule (Step (registrationRejected [62])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noSlicesAbortsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false)], deed := aborts registrationProcedure, done := true }
  broken := { facts := [(forUpdate, false)], deed := aborts registrationProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesAborts.watch : Watch noSlicesAborts where read := fun es => onlyAbout (noSlicesAbortsCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [62]) [62] es)

def noSlicesInAreaCases : List StepCase :=
  [([integrityProtected, hasAllowedNssai, someRejectedInArea], [someSliceNotRejected, snpnMode, carries 0x1d, forUpdate], [stores currentTaiRoaming, memorizesTaiForSlice, enters limitedService, performs cellSearch]),
   ([integrityProtected, hasConfiguredNssai, someRejectedInArea], [someSliceNotRejected, snpnMode, carries 0x1d, forUpdate], [stores currentTaiRoaming, memorizesTaiForSlice, enters limitedService, performs cellSearch]),
   ([integrityProtected, hasAllowedNssai, someRejectedInArea, snpnMode], [someSliceNotRejected, forUpdate], [stores currentTaiRoamingSnpn, memorizesTaiForSlice, enters limitedService, performs cellSearch]),
   ([integrityProtected, hasConfiguredNssai, someRejectedInArea, snpnMode], [someSliceNotRejected, forUpdate], [stores currentTaiRoamingSnpn, memorizesTaiForSlice, enters limitedService, performs cellSearch]),
   ([integrityProtected, someRejectedInArea], [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, snpnMode, forUpdate], [stores currentTaiRoaming, enters limitedService, performs cellSearch]),
   ([integrityProtected, someRejectedInArea, snpnMode], [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, forUpdate], [stores currentTaiRoamingSnpn, enters limitedService, performs cellSearch])]

/-- #62, integrity protected: if all the S-NSSAIs of the allowed and configured NSSAI or, without both, of the default configured NSSAI are rejected, and one for the current registration area, the UE stores the current TAI as forbidden for roaming, enters 5GMM-DEREGISTERED.LIMITED-SERVICE and searches for a suitable cell in another tracking area; in the first case it memorizes why it stored it and, outside SNPN access operation mode, does all this only if no forbidden TAIs for roaming came. -/
abbrev noSlicesInArea : Rule (Step (registrationRejected [62])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noSlicesInAreaCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (integrityProtected, true), (hasAllowedNssai, true), (someRejectedInArea, true), (someSliceNotRejected, false), (snpnMode, false), (carries 0x1d, false)], deed := stores currentTaiRoaming, done := true }
  broken := { facts := [(forUpdate, false), (integrityProtected, true), (hasAllowedNssai, true), (someRejectedInArea, true), (someSliceNotRejected, false), (snpnMode, false), (carries 0x1d, false)], deed := stores currentTaiRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesInArea.watch : Watch noSlicesInArea where read := fun es => onlyAbout (noSlicesInAreaCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [62]) [62] es)

def refusedSlicesSelectionCases : List StepCase :=
  [([hasAllowedNssai], [someSliceNotRejected, someRejectedInArea], [performs plmnOrSnpnSelection]),
   ([hasConfiguredNssai], [someSliceNotRejected, someRejectedInArea], [performs plmnOrSnpnSelection]),
   ([hasConfiguredNssai, allRejectedForGood], [someSliceNotRejected, someRejectedInArea, hasAllowedNssai], [disablesN1ForPlmn])]

/-- #62: if all the S-NSSAIs of the allowed or configured NSSAI are rejected and none for the current registration area, the UE may perform a PLMN selection or SNPN selection; without allowed NSSAI, and with each S-NSSAI of its configured NSSAI rejected for the PLMN or SNPN or for failed or revoked NSSAA, it may disable the N1 mode capability for the current PLMN or SNPN. -/
abbrev refusedSlicesSelection : Rule (Step (registrationRejected [62])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase refusedSlicesSelectionCases
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, true), (someSliceNotRejected, false), (someRejectedInArea, false)], deed := performs plmnOrSnpnSelection, done := true }
  broken := { facts := [(hasAllowedNssai, true), (someSliceNotRejected, false), (someRejectedInArea, false)], deed := performs plmnOrSnpnSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedSlicesSelection.watch : Watch refusedSlicesSelection where read := fun es => onlyAbout (refusedSlicesSelectionCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [62]) [62] es)

def refusedNon3gppStatusCases : List StepCase :=
  [([], [], [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes lastTai, deletes taiList, resets registrationCounter, enters deregistered, disablesN1 .non]),
   ([], [samePlmnOnBoth], [deletes guti5g, deletes ngKsi])]

/-- #72: the UE sets 5U3 ROAMING NOT ALLOWED, stores it, deletes last visited registered TAI and TAI list, resets the registration attempt counter, enters 5GMM-DEREGISTERED and disables the N1 mode capability for non-3GPP access; unless it is registering or registered to the same PLMN over 3GPP access, it deletes 5G-GUTI and ngKSI too. -/
abbrev refusedNon3gppStatus : Rule (Step (registrationRejected [72])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase refusedNon3gppStatusCases
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedNon3gppStatus.watch : Watch refusedNon3gppStatus where read := fun es => onlyAbout (refusedNon3gppStatusCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [72]) [72] es)

def noNon3gppKeepsIdsCases : List StepCase :=
  [([samePlmnOnBoth], [], [deletes guti5g, deletes ngKsi])]

/-- #72: a UE registering or registered to the same PLMN over 3GPP access does not delete its 5G-GUTI and ngKSI. -/
abbrev noNon3gppKeepsIds : Rule (Step (registrationRejected [72])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noNon3gppKeepsIdsCases
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNon3gppKeepsIds.watch : Watch noNon3gppKeepsIds where read := fun es => onlyAbout (noNon3gppKeepsIdsCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [72]) [72] es)

def noNon3gppMaySearchCases : List StepCase :=
  [([], [], [searchesAtOption])]

/-- #72: the UE may enter 5GMM-DEREGISTERED.PLMN-SEARCH to perform a PLMN selection. -/
abbrev noNon3gppMaySearch : Rule (Step (registrationRejected [72])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noNon3gppMaySearchCases
  demands x := x.done = true
  respected := { facts := [], deed := searchesAtOption, done := true }
  broken := { facts := [], deed := searchesAtOption, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNon3gppMaySearch.watch : Watch noNon3gppMaySearch where read := fun es => onlyAbout (noNon3gppMaySearchCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [72]) [72] es)

def unauthorizedResetsCases : List StepCase :=
  [([], [], [resets registrationCounter]),
   ([over .gpp, singleRegistration], [forUpdate], [resets attachCounter]),
   ([forUpdate, over .gpp, singleRegistration], [], [resets tauCounter]),
   ([over .non], [], [performs networkSelection])]

/-- #73: the UE resets the registration attempt counter and, in single-registration mode for a message over 3GPP access, the attach attempt counter, or the tracking area updating attempt counter at an update; for non-3GPP access, it performs network selection. -/
abbrev unauthorizedResets : Rule (Step (registrationRejected [73])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase unauthorizedResetsCases
  demands x := x.done = true
  respected := { facts := [], deed := resets registrationCounter, done := true }
  broken := { facts := [], deed := resets registrationCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedResets.watch : Watch unauthorizedResets where read := fun es => onlyAbout (unauthorizedResetsCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [73]) [73] es)

def snpnSearchesCases : List StepCase :=
  [([over .gpp], [registeredForOnboarding], [enters plmnSearch, performs snpnSelection]),
   ([over .non], [registeredForOnboarding], [enters limitedService, performs networkSelection]),
   ([registeredForOnboarding], [], [enters plmnSearch]),
   ([integrityProtected, supportsOtherAccessToSameSnpn], [], [performs otherAccessLikewise])]

/-- #74, #75: for 3GPP access, the UE enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs an SNPN selection, for non-3GPP access LIMITED-SERVICE and network selection; registering for onboarding services in SNPN, PLMN-SEARCH in any case. If the message was successfully integrity checked and the UE supports registration to the same SNPN over the other access, it handles the 5GMM parameters and state for that access likewise. -/
abbrev snpnSearches : Rule (Step (registrationRejected [74, 75])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase snpnSearchesCases
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (registeredForOnboarding, false)], deed := enters plmnSearch, done := true }
  broken := { facts := [(over .gpp, true), (registeredForOnboarding, false)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnSearches.watch : Watch snpnSearches where read := fun es => onlyAbout (snpnSearchesCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [74, 75]) [74, 75] es)

def servicesAbortCases : List StepCase :=
  [([], [], [aborts registrationProcedure]),
   ([causeIs 79], [forUpdate], [entersAttemptingOrSearch]),
   ([causeIs 81], [], [entersAttemptingOrSearch]),
   ([causeIs 82], [], [entersAttemptingOrSearch]),
   ([causeIs 80], [forUpdate], [setsUpdateStatus notUpdated, resets registrationCounter]),
   ([causeIs 81], [], [setsUpdateStatus notUpdated, resets registrationCounter]),
   ([causeIs 82], [], [setsUpdateStatus notUpdated, resets registrationCounter]),
   ([causeIs 80], [forUpdate], [selectsPlmnFor80, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi]),
   ([causeIs 80, integrityProtected, countsForDisaster], [forUpdate], [maximizesDisasterCounter]),
   ([causeIs 80, disasterTaiRemoved], [forUpdate], [putsTaiBack]),
   ([causeIs 80, over .gpp, singleRegistration], [forUpdate], [setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered]),
   ([causeIs 81, n3iwfGiven], [selectsBySliceN3iwf], [ignoresGivenN3iwf]),
   ([causeIs 82, tnanGiven], [selectsBySliceTngf], [ignoresGivenTnan])]

/-- #79, #81, #82: the UE aborts the procedure and enters 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION or PLMN-SEARCH; for #80, PLMN-SEARCH, and it performs PLMN selection. For #80 to #82 it sets 5U2 NOT UPDATED and resets the registration attempt counter. -/
abbrev servicesAbort : Rule (Step (registrationRejected [79, 80, 81, 82])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase servicesAbortCases
  demands x := x.done = true
  respected := { facts := [], deed := aborts registrationProcedure, done := true }
  broken := { facts := [], deed := aborts registrationProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servicesAbort.watch : Watch servicesAbort where read := fun es => onlyAbout (servicesAbortCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [79, 80, 81, 82]) [79, 80, 81, 82] es)

def mayUseGivenGatewayCases : List StepCase :=
  [([causeIs 81, n3iwfGiven, selectsBySliceN3iwf], [], [usesGivenN3iwf]),
   ([causeIs 82, tnanGiven, selectsBySliceTngf], [], [usesGivenTnan])]

/-- #81, #82: a UE that supports the selection by slices may use the N3IWF identifier, or the TNAN information, received to select another one before an immediate new attempt. -/
abbrev mayUseGivenGateway : Rule (Step (registrationRejected [79, 80, 81, 82])) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase mayUseGivenGatewayCases
  demands x := x.done = true
  respected := { facts := [(causeIs 81, true), (n3iwfGiven, true), (selectsBySliceN3iwf, true)], deed := usesGivenN3iwf, done := true }
  broken := { facts := [(causeIs 81, true), (n3iwfGiven, true), (selectsBySliceN3iwf, true)], deed := usesGivenN3iwf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseGivenGateway.watch : Watch mayUseGivenGateway where read := fun es => onlyAbout (mayUseGivenGatewayCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [79, 80, 81, 82]) [79, 80, 81, 82] es)

def forgetsForNewGatewayCases : List StepCase :=
  [([picksNewGateway], [], [forgetsAllForNew])]

/-- If the UE has selected a new N3IWF or TNAN for another initial registration after #81 or #82, it deletes 5G-GUTI, last visited registered TAI, TAI list and ngKSI. -/
abbrev forgetsForNewGateway : Rule (Step afterGatewayReject) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forgetsForNewGatewayCases
  demands x := x.done = true
  respected := { facts := [(picksNewGateway, true)], deed := forgetsAllForNew, done := true }
  broken := { facts := [(picksNewGateway, true)], deed := forgetsAllForNew, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgetsForNewGateway.watch : Watch forgetsForNewGateway where read := fun es => onlyAbout (forgetsForNewGatewayCases.flatMap (·.2.2)) (ueSteps afterGatewayReject .whole es)

def withoutUavIdAgainCases : List StepCase :=
  [([], [uasEnabledAgain], [includesUavIdAgain])]

/-- After #79, until a CONFIGURATION UPDATE COMMAND says that UAS services are enabled, the UE does not include its CAA-level UAV ID when it tries again to register to the same PLMN. -/
abbrev withoutUavIdAgain : Rule (Step afterUasReject) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase withoutUavIdAgainCases
  demands x := x.done = false
  respected := { facts := [(uasEnabledAgain, false)], deed := includesUavIdAgain, done := false }
  broken := { facts := [(uasEnabledAgain, false)], deed := includesUavIdAgain, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def withoutUavIdAgain.watch : Watch withoutUavIdAgain where read := fun es => onlyAbout (withoutUavIdAgainCases.flatMap (·.2.2)) (ueSteps afterUasReject .whole es)

def waitsAfterDisasterRejectCases : List StepCase :=
  [([disasterSamePlmn, within12To24Hours], [], [registersForDisasterHere]),
   ([within3To10Minutes], [], [registersForDisasterHere])]

/-- After #80, the UE does not attempt to register for disaster roaming on the PLMN that sent it: for the same PLMN with disaster condition, for a time that it takes between 12 and 24 hours; for any, for one between 3 and 10 minutes. -/
abbrev waitsAfterDisasterReject : Rule (Step afterDisasterReject) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase waitsAfterDisasterRejectCases
  demands x := x.done = false
  respected := { facts := [(disasterSamePlmn, true), (within12To24Hours, true)], deed := registersForDisasterHere, done := false }
  broken := { facts := [(disasterSamePlmn, true), (within12To24Hours, true)], deed := registersForDisasterHere, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsAfterDisasterReject.watch : Watch waitsAfterDisasterReject where read := fun es => onlyAbout (waitsAfterDisasterRejectCases.flatMap (·.2.2)) (ueSteps afterDisasterReject .whole es)

def takesPeiRefusedCases : List StepCase :=
  [([causeIs 5], [], [entersNoSupiFor5]),
   ([causeIs 5, over .gpp, supportsOtherAccess], [], [handlesOtherAccessFor5]),
   ([causeIs 5, over .non, withIntegrity, supportsOtherAccess], [], [handlesOtherAccessFor5])]

/-- #5: the UE enters 5GMM-DEREGISTERED.NO-SUPI. For a message over 3GPP access, or over non-3GPP access with integrity protection, a UE that supports the registration procedure over the other access handles the parameters and state for this access likewise. -/
abbrev takesPeiRefused : Rule (Step emergencyRefused) where
  sources := [⟨"24.501", "5.5.1.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesPeiRefusedCases
  demands x := x.done = true
  respected := { facts := [(causeIs 5, true)], deed := entersNoSupiFor5, done := true }
  broken := { facts := [(causeIs 5, true)], deed := entersNoSupiFor5, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesPeiRefused.watch : Watch takesPeiRefused where read := fun es => onlyAbout (takesPeiRefusedCases.flatMap (·.2.2)) (ueSteps emergencyRefused .whole es)

def tellsEmergencyRefusedCases : List StepCase :=
  [([], [causeIs 5], [actsAsOrdinaryReject]),
   ([], [causeIs 5, sharedNetwork], [tellsUpperFailure]),
   ([sharedNetwork, sharedByTelling], [], [tellsUpperFailure]),
   ([sharedNetwork], [sharedByTelling], [selectsInShared])]

/-- For any cause but #5 in the rejection of an emergency registration, the UE does what 5.5.1.2.5 says; outside a shared network, it informs the upper layers of the failure. In a shared network, whatever the cause, it does so or attempts to select a PLMN or SNPN of the shared network. -/
abbrev tellsEmergencyRefused : Rule (Step emergencyRefused) where
  sources := [⟨"24.501", "5.5.1.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tellsEmergencyRefusedCases
  demands x := x.done = true
  respected := { facts := [(causeIs 5, false)], deed := actsAsOrdinaryReject, done := true }
  broken := { facts := [(causeIs 5, false)], deed := actsAsOrdinaryReject, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsEmergencyRefused.watch : Watch tellsEmergencyRefused where read := fun es => onlyAbout (tellsEmergencyRefusedCases.flatMap (·.2.2)) (ueSteps emergencyRefused .whole es)

def tellsEmergencyFailedCases : List StepCase :=
  [([], [], [actsAsAbnormalCase]),
   ([], [sharedNetwork], [tellsUpperEitherFailure]),
   ([sharedNetwork, sharedByTelling], [], [tellsUpperFailure]),
   ([sharedNetwork], [sharedByTelling], [selectsInShared])]

/-- If an emergency registration fails by an abnormal case, the UE does what 5.5.1.2.7 says; outside a shared network, it informs the upper layers of the failure to access the network or of the procedure, and in one it informs them of the failure of the procedure or attempts to select a PLMN or SNPN of the shared network. -/
abbrev tellsEmergencyFailed : Rule (Step emergencyFailedOddly) where
  sources := [⟨"24.501", "5.5.1.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tellsEmergencyFailedCases
  demands x := x.done = true
  respected := { facts := [], deed := actsAsAbnormalCase, done := true }
  broken := { facts := [], deed := actsAsAbnormalCase, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsEmergencyFailed.watch : Watch tellsEmergencyFailed where read := fun es => onlyAbout (tellsEmergencyFailedCases.flatMap (·.2.2)) (ueSteps emergencyFailedOddly .whole es)

def triesPickedNetworkCases : List StepCase :=
  [([sharedNotTried], [movesEmergencyPdu], [registersForEmergencyHere]),
   ([sharedNotTried, movesEmergencyPdu, pickedEquivalent], [], [registersForEmergencyHere]),
   ([sharedNotTried, movesEmergencyPdu], [pickedEquivalent], [selectsOnceMore, registersForEmergencyHere])]

/-- With a PLMN or SNPN of the shared network selected after its emergency registration failed, the UE initiates an initial registration for emergency services if it has not attempted one there; if the failed request was to move an existing emergency PDU session and the network selected is not equivalent, it performs a selection again first. -/
abbrev triesPickedNetwork : Rule (Step emergencyNetworkPicked) where
  sources := [⟨"24.501", "5.5.1.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase triesPickedNetworkCases
  demands x := x.done = true
  respected := { facts := [(sharedNotTried, true), (movesEmergencyPdu, false)], deed := registersForEmergencyHere, done := true }
  broken := { facts := [(sharedNotTried, true), (movesEmergencyPdu, false)], deed := registersForEmergencyHere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triesPickedNetwork.watch : Watch triesPickedNetwork where read := fun es => onlyAbout (triesPickedNetworkCases.flatMap (·.2.2)) (ueSteps emergencyNetworkPicked .whole es)

def notTwiceForEmergencyCases : List StepCase :=
  [([], [sharedNotTried], [registersForEmergencyHere])]

/-- In a PLMN or SNPN of the shared network where the UE has already attempted an initial registration for emergency services, it does not initiate one again after the failure. -/
abbrev notTwiceForEmergency : Rule (Step emergencyNetworkPicked) where
  sources := [⟨"24.501", "5.5.1.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notTwiceForEmergencyCases
  demands x := x.done = false
  respected := { facts := [(sharedNotTried, false)], deed := registersForEmergencyHere, done := false }
  broken := { facts := [(sharedNotTried, false)], deed := registersForEmergencyHere, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notTwiceForEmergency.watch : Watch notTwiceForEmergency where read := fun es => onlyAbout (notTwiceForEmergencyCases.flatMap (·.2.2)) (ueSteps emergencyNetworkPicked .whole es)

def settlesEmergencySessionCases : List StepCase :=
  [([failsByReject], [], [actsAsOrdinaryReject]),
   ([failsByAuthReject], [], [actsAsAuthReject]),
   ([failsByBarring], [], [actsAsAbnormalCase, tellsUpperNoAccess]),
   ([failsAbnormally], [], [actsAsAbnormalCase]),
   ([failsByReject, stillSameNetwork], [fromHandoverPdn], [tellsOrRegistersForEmergency]),
   ([failsByAuthReject, stillSameNetwork], [fromHandoverPdn], [tellsOrRegistersForEmergency]),
   ([failsAbnormally, stillSameNetwork], [fromHandoverPdn], [tellsOrRegistersForEmergency]),
   ([failsByReject, stillEquivalentNetwork, fromHandoverPdn], [], [registersForEmergencyHere]),
   ([failsAbnormally, stillEquivalentNetwork, fromHandoverPdn], [], [registersForEmergencyHere])]

/-- After a REGISTRATION REJECT, an AUTHENTICATION REJECT or an abnormal case b), c), d) or e), the UE does what the clause about it says. After case b), it informs the upper layers of the failure to access the network. After the others, still in the selected PLMN or SNPN, it informs them of the failure or attempts initial registration for emergency services; it attempts it, there or in an equivalent network, if the session is a handover of an emergency PDN connection. -/
abbrev settlesEmergencySession : Rule (Step emergencySessionRefused) where
  sources := [⟨"24.501", "5.5.1.2.6A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase settlesEmergencySessionCases
  demands x := x.done = true
  respected := { facts := [(failsByReject, true)], deed := actsAsOrdinaryReject, done := true }
  broken := { facts := [(failsByReject, true)], deed := actsAsOrdinaryReject, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def settlesEmergencySession.watch : Watch settlesEmergencySession where read := fun es => onlyAbout (settlesEmergencySessionCases.flatMap (·.2.2)) (ueSteps emergencySessionRefused .whole es)

end FiveG.Nas
