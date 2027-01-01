import FiveG.Nas.Registration.UpdateVocabulary

/-! What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update (24.501 5.5.1.3.5) -/
namespace FiveG.Nas

def emmAsTauRejectCases : List StepCase :=
  [([forUpdate, causeIs 3, over .gpp, singleRegistration], [], [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi]),
   ([forUpdate, causeIs 6, over .gpp, singleRegistration], [], [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi]),
   ([forUpdate, causeIs 7, over .gpp, singleRegistration], [], [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi]),
   ([forUpdate, causeIs 9, over .gpp, singleRegistration], [], [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi]),
   ([forUpdate, causeIs 10, over .gpp, singleRegistration], [], [asTauReject emmState]),
   ([forUpdate, causeIs 11, over .gpp, singleRegistration], [], [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi, asTauReject tauCounter]),
   ([forUpdate, causeIs 12, over .gpp, singleRegistration], [], [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi, asTauReject tauCounter]),
   ([forUpdate, causeIs 13, over .gpp, singleRegistration], [], [asTauReject emmState, asTauReject epsStatus, asTauReject tauCounter]),
   ([forUpdate, causeIs 15, over .gpp, singleRegistration], [], [asTauReject emmState, asTauReject epsStatus, asTauReject tauCounter]),
   ([forUpdate, causeIs 22, over .gpp, singleRegistration], [], [asTauReject emmState, asTauReject epsStatus, asTauReject tauCounter]),
   ([forUpdate, causeIs 31, over .gpp, singleRegistration], [], [asTauReject emmState, asTauReject epsStatus, asTauReject tauCounter]),
   ([forUpdate, causeIs 36, over .gpp, singleRegistration], [snpnMode], [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi, asTauReject attachCounter]),
   ([forUpdate, causeIs 78, over .gpp, singleRegistration], [], [asTauReject emmState, asTauReject epsStatus, asTauReject tauCounter]),
   ([forUpdate, causeIs 3, over .gpp, singleRegistration, inEmmRegistered], [], [entersEmm emmDeregistered]),
   ([forUpdate, causeIs 6, over .gpp, singleRegistration, inEmmRegistered], [], [entersEmm emmDeregistered])]

/-- In single-registration mode, for a message over 3GPP access, the UE handles its EMM parameters as for a normal tracking area updating rejected with the same cause: the EMM state for all these causes, alone for #10; the EPS update status for the others; the 4G-GUTI, last visited registered TAI, TAI list and eKSI for #3, #6, #7, #9, #11, #12 and #36; the tracking area updating attempt counter for #11, #12, #13, #15, #22, #31 and #78; the attach attempt counter for #36, outside SNPN access operation mode. For #3 and #6, it leaves EMM-REGISTERED for EMM-DEREGISTERED if it is there. -/
abbrev emmAsTauReject : Rule (Step (registrationRejected [3, 6, 7, 9, 10, 11, 12, 13, 15, 22, 31, 36, 78])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase emmAsTauRejectCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (causeIs 3, true), (over .gpp, true), (singleRegistration, true)], deed := asTauReject emmState, done := true }
  broken := { facts := [(forUpdate, true), (causeIs 3, true), (over .gpp, true), (singleRegistration, true)], deed := asTauReject emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emmAsTauReject.watch : Watch emmAsTauReject where read := fun es => onlyAbout (emmAsTauRejectCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [3, 6, 7, 9, 10, 11, 12, 13, 15, 22, 31, 36, 78]) [3, 6, 7, 9, 10, 11, 12, 13, 15, 22, 31, 36, 78] es)

def epsAfterUpdateRejectCases : List StepCase :=
  [([forUpdate, causeIs 27, singleRegistration, requestFor .gpp], [], [setsEpsStatus epsRoamingNotAllowed, resets tauCounter, entersEmm emmRegistered]),
   ([forUpdate, causeIs 76, singleRegistration, over .gpp], [], [setsEpsStatus epsRoamingNotAllowed, resets tauCounter, entersEmm emmRegistered]),
   ([forUpdate, causeIs 62, singleRegistration, over .gpp], [], [setsEpsStatus epsNotUpdated, resets tauCounter, entersEmm emmRegistered]),
   ([forUpdate, causeIs 79, singleRegistration, over .gpp], [], [setsEpsStatus epsNotUpdated, resets tauCounter, entersEmm emmRegistered]),
   ([forUpdate, causeIs 80, singleRegistration, over .gpp], [], [setsEpsStatus epsNotUpdated, resets tauCounter, entersEmm emmRegistered])]

/-- In single-registration mode, for 3GPP access, the UE sets the EPS update status to EU3 ROAMING NOT ALLOWED for #27 and #76, to EU2 NOT UPDATED for #62, #79 and #80, resets the tracking area updating attempt counter and enters EMM-REGISTERED. -/
abbrev epsAfterUpdateReject : Rule (Step (registrationRejected [27, 62, 76, 79, 80])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase epsAfterUpdateRejectCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (causeIs 27, true), (singleRegistration, true), (requestFor .gpp, true)], deed := setsEpsStatus epsRoamingNotAllowed, done := true }
  broken := { facts := [(forUpdate, true), (causeIs 27, true), (singleRegistration, true), (requestFor .gpp, true)], deed := setsEpsStatus epsRoamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsAfterUpdateReject.watch : Watch epsAfterUpdateReject where read := fun es => onlyAbout (epsAfterUpdateRejectCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [27, 62, 76, 79, 80]) [27, 62, 76, 79, 80] es)

def roamingRefusedInUpdateCases : List StepCase :=
  [([forUpdate, over .gpp], [], [enters registeredPlmnSearch]),
   ([forUpdate, over .non], [], [enters registeredLimited]),
   ([forUpdate], [snpnMode, carries 0x1d, registeredInS1Mode], [removesTaiFromList]),
   ([forUpdate, singleRegistration], [snpnMode, carries 0x1d], [removesTaiFromList])]

/-- #13: the UE enters 5GMM-REGISTERED.PLMN-SEARCH for 3GPP access and 5GMM-REGISTERED.LIMITED-SERVICE for non-3GPP access; outside SNPN access operation mode, without forbidden TAIs for roaming in the message, and unless it is registered in S1 mode in dual-registration mode, it removes the current TAI from its TAI list. -/
abbrev roamingRefusedInUpdate : Rule (Step (registrationRejected [13])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase roamingRefusedInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (over .gpp, true)], deed := enters registeredPlmnSearch, done := true }
  broken := { facts := [(forUpdate, true), (over .gpp, true)], deed := enters registeredPlmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roamingRefusedInUpdate.watch : Watch roamingRefusedInUpdate where read := fun es => onlyAbout (roamingRefusedInUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [13]) [13] es)

def noCellInUpdateCases : List StepCase :=
  [([forUpdate], [], [enters registeredLimited]),
   ([forUpdate], [snpnMode, carries 0x1d, integrityProtected], [stores currentTaiRoaming, removesTaiFromList]),
   ([forUpdate], [snpnMode, carries 0x1d, satelliteBarredCause, carries 0x63], [stores currentTaiRoaming, removesTaiFromList]),
   ([forUpdate, snpnMode], [], [removesTaiFromList]),
   ([forUpdate, updatesForEmergencyFallback], [], [selectsEutraForFallback]),
   ([forUpdate], [updatesForEmergencyFallback], [performs cellSearch])]

/-- #15: the UE enters 5GMM-REGISTERED.LIMITED-SERVICE. Outside SNPN access operation mode, without forbidden TAIs for roaming in the message, and unless an integrity protected message says that satellite NG-RAN is not allowed in the PLMN or has the Access technology utilization control IE, it stores the current TAI as forbidden for roaming and removes it from its TAI list; in SNPN access operation mode, it always removes it from its TAI list. It then selects an E-UTRA cell if it updated for an emergency services fallback, or else searches for a suitable cell in another tracking area. -/
abbrev noCellInUpdate : Rule (Step (registrationRejected [15])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noCellInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := enters registeredLimited, done := true }
  broken := { facts := [(forUpdate, true)], deed := enters registeredLimited, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellInUpdate.watch : Watch noCellInUpdate where read := fun es => onlyAbout (noCellInUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [15]) [15] es)

def congestionInUpdateCases : List StepCase :=
  [([forUpdate], [], [aborts registrationProcedure, performs staysInCell, performs cellReselection]),
   ([forUpdate], [updatesForEmergencySession], [setsUpdateStatus notUpdated, resets registrationCounter, enters attemptingUpdate]),
   ([forUpdate, forMmtelOrIms], [], [notifiesCongestion])]

/-- #22: the UE aborts the update, stays in its cell and applies the normal cell reselection; unless the update was for an emergency PDU session, it sets 5U2 NOT UPDATED, resets the registration attempt counter and enters 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE; if it updated for an MMTEL voice or video call or IMS registration signalling, or to recover the connection during one, it tells the upper layers of the congestion. -/
abbrev congestionInUpdate : Rule (Step (registrationRejected [22])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase congestionInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := aborts registrationProcedure, done := true }
  broken := { facts := [(forUpdate, true)], deed := aborts registrationProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionInUpdate.watch : Watch congestionInUpdate where read := fun es => onlyAbout (congestionInUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [22]) [22] es)

def noN1InUpdateCases : List StepCase :=
  [([forUpdate], [], [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, enters registeredLimited])]

/-- #27: the UE sets and stores 5U3 ROAMING NOT ALLOWED, resets the registration attempt counter and enters 5GMM-REGISTERED.LIMITED-SERVICE. -/
abbrev noN1InUpdate : Rule (Step (registrationRejected [27])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noN1InUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(forUpdate, true)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noN1InUpdate.watch : Watch noN1InUpdate where read := fun es => onlyAbout (noN1InUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [27]) [27] es)

def redirectInUpdateCases : List StepCase :=
  [([forUpdate], [], [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, enters registeredLimited, disablesN1 .gpp]),
   ([forUpdate, eutraWasDisabled], [], [enablesEutra])]

/-- #31: the UE sets and stores 5U3 ROAMING NOT ALLOWED, resets the registration attempt counter, enters 5GMM-REGISTERED.LIMITED-SERVICE, enables E-UTRA if it was disabled and disables N1 mode for 3GPP access. -/
abbrev redirectInUpdate : Rule (Step (registrationRejected [31])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase redirectInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(forUpdate, true)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectInUpdate.watch : Watch redirectInUpdate where read := fun es => onlyAbout (redirectInUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [31]) [31] es)

def noSlicesInUpdateCases : List StepCase :=
  [([forUpdate], [], [aborts registrationProcedure, enters attemptingUpdate])]

/-- #62: the UE aborts the update and enters 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE. -/
abbrev noSlicesInUpdate : Rule (Step (registrationRejected [62])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noSlicesInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := aborts registrationProcedure, done := true }
  broken := { facts := [(forUpdate, true)], deed := aborts registrationProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesInUpdate.watch : Watch noSlicesInUpdate where read := fun es => onlyAbout (noSlicesInUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [62]) [62] es)

def noSlicesInAreaUpdateCases : List StepCase :=
  [([forUpdate, integrityProtected, hasAllowedNssai, someRejectedInArea, rejectFromRaTai], [someSliceNotRejected, snpnMode, carries 0x1d], [storesAreaTaisRoaming, enters registeredLimited, performs cellSearch]),
   ([forUpdate, integrityProtected, hasAllowedNssai, someRejectedInArea, rejectFromRaTai, snpnMode], [someSliceNotRejected], [storesAreaTaisRoamingSnpn, enters registeredLimited, performs cellSearch]),
   ([forUpdate, integrityProtected, hasAllowedNssai, someRejectedInArea], [someSliceNotRejected, rejectFromRaTai, snpnMode, carries 0x1d], [stores currentTaiRoaming, enters registeredLimited, performs cellSearch]),
   ([forUpdate, integrityProtected, hasAllowedNssai, someRejectedInArea, snpnMode], [someSliceNotRejected, rejectFromRaTai], [stores currentTaiRoamingSnpn, enters registeredLimited, performs cellSearch]),
   ([forUpdate, integrityProtected, hasConfiguredNssai, someRejectedInArea, rejectFromRaTai], [someSliceNotRejected, snpnMode, carries 0x1d], [storesAreaTaisRoaming, enters registeredLimited, performs cellSearch]),
   ([forUpdate, integrityProtected, hasConfiguredNssai, someRejectedInArea, rejectFromRaTai, snpnMode], [someSliceNotRejected], [storesAreaTaisRoamingSnpn, enters registeredLimited, performs cellSearch]),
   ([forUpdate, integrityProtected, hasConfiguredNssai, someRejectedInArea], [someSliceNotRejected, rejectFromRaTai, snpnMode, carries 0x1d], [stores currentTaiRoaming, enters registeredLimited, performs cellSearch]),
   ([forUpdate, integrityProtected, hasConfiguredNssai, someRejectedInArea, snpnMode], [someSliceNotRejected, rejectFromRaTai], [stores currentTaiRoamingSnpn, enters registeredLimited, performs cellSearch])]

/-- #62, integrity protected, with all S-NSSAIs of the allowed or configured NSSAI rejected and some for the current registration area: the UE stores as forbidden for roaming, for the current SNPN in SNPN access operation mode and outside it without forbidden TAIs for roaming in the message, the TAIs of the registration area if the message came from one of them, or else the current TAI; it enters 5GMM-REGISTERED.LIMITED-SERVICE and searches for a suitable cell in another tracking area. -/
abbrev noSlicesInAreaUpdate : Rule (Step (registrationRejected [62])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noSlicesInAreaUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (integrityProtected, true), (hasAllowedNssai, true), (someRejectedInArea, true), (rejectFromRaTai, true), (someSliceNotRejected, false), (snpnMode, false), (carries 0x1d, false)], deed := storesAreaTaisRoaming, done := true }
  broken := { facts := [(forUpdate, true), (integrityProtected, true), (hasAllowedNssai, true), (someRejectedInArea, true), (rejectFromRaTai, true), (someSliceNotRejected, false), (snpnMode, false), (carries 0x1d, false)], deed := storesAreaTaisRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesInAreaUpdate.watch : Watch noSlicesInAreaUpdate where read := fun es => onlyAbout (noSlicesInAreaUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [62]) [62] es)

def servicesRefusedInUpdateCases : List StepCase :=
  [([forUpdate, causeIs 79], [], [aborts registrationProcedure, setsUpdateStatus notUpdated, resets registrationCounter, enters attemptingUpdate]),
   ([forUpdate, causeIs 80], [], [aborts registrationProcedure, setsUpdateStatus notUpdated, resets registrationCounter, enters registeredPlmnSearch, performs plmnSelection]),
   ([forUpdate, causeIs 80, integrityProtected, countsForDisaster], [], [maximizesDisasterCounter]),
   ([forUpdate, causeIs 80, disasterTaiRemoved], [], [putsTaiBack])]

/-- #79: the UE aborts the update, sets 5U2 NOT UPDATED, resets the registration attempt counter and enters 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE. #80: the same but it enters 5GMM-REGISTERED.PLMN-SEARCH and selects a PLMN, and, integrity checked, sets to its maximum the PLMN-specific attempt counter that it keeps for the PLMN with disaster condition. If it had taken the current TAI out of a list of forbidden tracking areas to try disaster roaming there, it puts it back. -/
abbrev servicesRefusedInUpdate : Rule (Step (registrationRejected [79, 80])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase servicesRefusedInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (causeIs 79, true)], deed := aborts registrationProcedure, done := true }
  broken := { facts := [(forUpdate, true), (causeIs 79, true)], deed := aborts registrationProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servicesRefusedInUpdate.watch : Watch servicesRefusedInUpdate where read := fun es => onlyAbout (servicesRefusedInUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [79, 80]) [79, 80] es)

def notDerivedInUpdateCases : List StepCase :=
  [([forUpdate], [], [setsUpdateStatus notUpdated, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered]),
   ([forUpdate, updatesForEmergencyFallback], [], [selectsEutraForFallback]),
   ([forUpdate], [updatesForEmergencySession, updatesForEmergencyFallback], [startsInitialAfterReject])]

/-- #9: the UE sets and stores 5U2 NOT UPDATED, deletes 5G-GUTI, last visited registered TAI, TAI list and ngKSI and enters 5GMM-DEREGISTERED; if it updated for an emergency services fallback it selects an E-UTRA cell, and if it updated neither for that nor for an emergency PDU session it then initiates an initial registration. -/
abbrev notDerivedInUpdate : Rule (Step (registrationRejected [9])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase notDerivedInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := setsUpdateStatus notUpdated, done := true }
  broken := { facts := [(forUpdate, true)], deed := setsUpdateStatus notUpdated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notDerivedInUpdate.watch : Watch notDerivedInUpdate where read := fun es => onlyAbout (notDerivedInUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [9]) [9] es)

def implicitlyGoneInUpdateCases : List StepCase :=
  [([forUpdate], [], [enters normalService, dropsMappedContexts]),
   ([forUpdate, updatesForEmergencyFallback], [], [selectsEutraForFallback]),
   ([forUpdate], [updatesForEmergencySession, updatesForEmergencyFallback], [startsInitialAfterReject])]

/-- #10: the UE enters 5GMM-DEREGISTERED.NORMAL-SERVICE and deletes any mapped or partial native 5G NAS security context; then the same as for #9 about the fallback and the initial registration. -/
abbrev implicitlyGoneInUpdate : Rule (Step (registrationRejected [10])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase implicitlyGoneInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := enters normalService, done := true }
  broken := { facts := [(forUpdate, true)], deed := enters normalService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def implicitlyGoneInUpdate.watch : Watch implicitlyGoneInUpdate where read := fun es => onlyAbout (implicitlyGoneInUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [10]) [10] es)

def takesReturnRangeOnRejectCases : List StepCase :=
  [([forUpdate, causeIs 11, supportsMint, givenReturnRange], [], [takesReturnRange]),
   ([forUpdate, causeIs 13, supportsMint, givenReturnRange], [], [takesReturnRange])]

/-- #11, #13: a UE that supports MINT and is given a disaster return wait range deletes the one that it has stored, if any, and stores the new one. -/
abbrev takesReturnRangeOnReject : Rule (Step (registrationRejected [11, 13])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase takesReturnRangeOnRejectCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (causeIs 11, true), (supportsMint, true), (givenReturnRange, true)], deed := takesReturnRange, done := true }
  broken := { facts := [(forUpdate, true), (causeIs 11, true), (supportsMint, true), (givenReturnRange, true)], deed := takesReturnRange, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesReturnRangeOnReject.watch : Watch takesReturnRangeOnReject where read := fun es => onlyAbout (takesReturnRangeOnRejectCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [11, 13]) [11, 13] es)

def sharedNetworkListsCases : List StepCase :=
  [([forUpdate, sharedNetwork, causeIs 11], [snpnMode, inConnectedMobility], [storesChosenPlmn]),
   ([forUpdate, sharedNetwork, causeIs 36], [snpnMode, inConnectedMobility], [storesChosenPlmn]),
   ([forUpdate, sharedNetwork, causeIs 73], [snpnMode, inConnectedMobility], [storesChosenPlmn]),
   ([forUpdate, sharedNetwork, causeIs 12], [inConnectedMobility], [storesConstructedTai]),
   ([forUpdate, sharedNetwork, causeIs 13], [inConnectedMobility], [storesConstructedTai]),
   ([forUpdate, sharedNetwork, causeIs 15], [inConnectedMobility], [storesConstructedTai]),
   ([forUpdate, sharedNetwork, causeIs 62], [inConnectedMobility], [storesConstructedTai]),
   ([forUpdate, sharedNetwork, snpnMode, causeIs 36], [inConnectedMobility], [storesChosenSnpnForNow]),
   ([forUpdate, sharedNetwork, snpnMode, causeIs 74], [inConnectedMobility], [storesChosenSnpnForNow]),
   ([forUpdate, sharedNetwork, snpnMode, causeIs 75], [inConnectedMobility], [storesChosenSnpnForGood])]

/-- In a shared network, the UE stores the chosen PLMN identity as forbidden for #11, #36 and #73, the chosen SNPN identity as temporarily forbidden for #36 and #74 and permanently forbidden for #75, and the TAI constructed from the chosen identity in the list that suits #12, #13, #15 and #62. -/
abbrev sharedNetworkLists : Rule (Step (registrationRejected [11, 12, 13, 15, 36, 62, 73, 74, 75])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase sharedNetworkListsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (sharedNetwork, true), (causeIs 11, true), (snpnMode, false), (inConnectedMobility, false)], deed := storesChosenPlmn, done := true }
  broken := { facts := [(forUpdate, true), (sharedNetwork, true), (causeIs 11, true), (snpnMode, false), (inConnectedMobility, false)], deed := storesChosenPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedNetworkLists.watch : Watch sharedNetworkLists where read := fun es => onlyAbout (sharedNetworkListsCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [11, 12, 13, 15, 36, 62, 73, 74, 75]) [11, 12, 13, 15, 36, 62, 73, 74, 75] es)

def mayKeepListsInConnectedCases : List StepCase :=
  [([forUpdate, sharedNetwork, inConnectedMobility, causeIs 11], [], [skipsForbiddenLists]),
   ([forUpdate, sharedNetwork, inConnectedMobility, causeIs 12], [], [skipsForbiddenLists]),
   ([forUpdate, sharedNetwork, inConnectedMobility, causeIs 13], [], [skipsForbiddenLists]),
   ([forUpdate, sharedNetwork, inConnectedMobility, causeIs 15], [], [skipsForbiddenLists]),
   ([forUpdate, sharedNetwork, inConnectedMobility, causeIs 36], [], [skipsForbiddenLists]),
   ([forUpdate, sharedNetwork, inConnectedMobility, causeIs 62], [], [skipsForbiddenLists]),
   ([forUpdate, sharedNetwork, inConnectedMobility, causeIs 73], [], [skipsForbiddenLists]),
   ([forUpdate, sharedNetwork, inConnectedMobility, causeIs 74], [], [skipsForbiddenLists]),
   ([forUpdate, sharedNetwork, inConnectedMobility, causeIs 75], [], [skipsForbiddenLists])]

/-- After a mobility registration update initiated in 5GMM-CONNECTED mode, it need not update its forbidden lists so. -/
abbrev mayKeepListsInConnected : Rule (Step (registrationRejected [11, 12, 13, 15, 36, 62, 73, 74, 75])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase mayKeepListsInConnectedCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (sharedNetwork, true), (inConnectedMobility, true), (causeIs 11, true)], deed := skipsForbiddenLists, done := true }
  broken := { facts := [(forUpdate, true), (sharedNetwork, true), (inConnectedMobility, true), (causeIs 11, true)], deed := skipsForbiddenLists, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayKeepListsInConnected.watch : Watch mayKeepListsInConnected where read := fun es => onlyAbout (mayKeepListsInConnectedCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [11, 12, 13, 15, 36, 62, 73, 74, 75]) [11, 12, 13, 15, 36, 62, 73, 74, 75] es)

def updatesAfterCongestionCases : List StepCase :=
  [([forUpdate, updateStillNeeded], [], [startsUpdateAgain])]

/-- When T3346 expires or is stopped after #22, the UE starts the update if it still needs it. -/
abbrev updatesAfterCongestion : Rule (Step rejectBackOffOver) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updatesAfterCongestionCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (updateStillNeeded, true)], deed := startsUpdateAgain, done := true }
  broken := { facts := [(forUpdate, true), (updateStillNeeded, true)], deed := startsUpdateAgain, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesAfterCongestion.watch : Watch updatesAfterCongestion where read := fun es => onlyAbout (updatesAfterCongestionCases.flatMap (·.2.2)) (ueSteps rejectBackOffOver .whole es)

end FiveG.Nas
